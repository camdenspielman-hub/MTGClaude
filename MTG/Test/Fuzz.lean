import MTG.Test.Harness
import MTG.Sight
import MTG.Cards.FDN

/-!
# Random games

Two or more random players, who see only what the rules let them see, play whole games with random
Foundations decks.  After every small step the position is checked against properties that must always hold,
whatever the players do.
-/

namespace MTG.Test
open MTG.Cards

/-- Properties of every position that can occur.  Returns what is wrong. -/
def invariants (total : Nat) (g : Game) : List String :=
  let zones : List (ZoneKind × List ObjId) :=
    [(.battlefield, g.battlefield), (.stack, g.stack), (.exile, g.exile), (.command, g.command)] ++
    g.players.toList.flatMap fun p => [(.library, p.library), (.hand, p.hand), (.graveyard, p.graveyard)]
  let all := zones.flatMap (·.2)
  let live := g.objs.toList.filter fun ob => ob.live && ob.zone != .outside
  let check (ok : Bool) (s : String) := if ok then [] else [s]
  -- 400.1: every object is in exactly the zone it says it's in
  zones.flatMap (fun (z, os) => os.flatMap fun o =>
    check ((g.obj o).zone == z) s!"object {o} is listed in {reprStr z} but says {reprStr (g.obj o).zone}" ++
    check (g.obj o).live s!"object {o} in {reprStr z} no longer exists") ++
  check (all.eraseDups.length == all.length) "an object is in two places" ++
  check (live.length == all.length) s!"{live.length} live objects but {all.length} in zones" ++
  -- 108: cards are never created or destroyed
  check ((live.filter (·.kind == .card)).length + (g.players.toList.zipIdx.map fun (p, i) =>
      if p.lost then (g.objs.toList.filter fun ob =>
        ob.kind == .card && ob.owner == i && ob.movedTo.isNone && ob.zone == .outside).length else 0).sum
    == total) "the number of cards changed" ++
  -- 401.1, 402.1, 404.1: those zones hold only their owner's cards
  (g.players.toList.zipIdx.flatMap fun (p, i) =>
    check ((p.library ++ p.hand ++ p.graveyard).all fun o => (g.obj o).owner == i)
      s!"player {i} has someone else's card") ++
  -- 704: with priority, no state-based action is waiting
  (match g.stage with
    | .priority p _ =>
      let e := g.env
      check (!(g.player p).lost) "a player who left the game has priority" ++
      check e.sbaGraveyard.isEmpty "a permanent should be in the graveyard" ++
      check e.sbaDestroy.isEmpty "a creature should have been destroyed" ++
      check e.sbaLosers.isEmpty "a player should have lost" ++
      check e.sbaUnattach.isEmpty "something is attached illegally" ++
      check g.pending.isEmpty "a trigger is waiting"
    | _ => []) ++
  -- 106.4: mana empties between steps
  (if g.stage matches .stepBegins then
    check (g.players.toList.all fun p => p.mana.all fun u =>
      u.rider.untilEndOfTurn || u.rider.untilEndOfCombat) "mana remained" else [])

/-- A random deck: cards of two colors plus colorless ones, and lands to match. -/
def randomDeck (r : Rng) : List Card × Rng := Id.run do
  let mut r := r
  let (cs, r') := r.sample 5 2
  r := r'
  let colors := cs.filterMap fun i => Color.all[i]?
  let pool := FDN.toArray.filter fun (_, c) =>
    c.front.colors.all colors.contains && !c.front.line.types.contains .land
  let extraLands := FDN.toArray.filter fun (_, c) =>
    c.front.line.types.contains .land && !c.front.line.supertypes.contains .basic
  let mut deck : List Card := []
  for _ in List.range 24 do
    let (i, r') := r.next pool.size
    r := r'
    let c := (pool[i]?.map (·.2)).getD default
    deck := c :: deck
    -- cheap cards are played more often than expensive ones
    if (c.front.manaCost.getD []).manaValue ≤ 4 then deck := c :: deck
  for _ in List.range 3 do
    let (i, r') := r.next extraLands.size
    r := r'
    deck := (extraLands[i]?.map (·.2)).getD default :: deck
  let basicFor : Color → Card
    | .white => named "Plains" | .blue => named "Island" | .black => named "Swamp"
    | .red => named "Mountain" | .green => named "Forest"
  for c in colors do deck := List.replicate 9 (basicFor c) ++ deck
  return (deck, r)

structure Report where
  seed : Nat
  steps : Nat := 0
  turns : Nat := 0
  outcome : Option Outcome := none
  problems : List String := []
  /-- names of cards that were on the stack or battlefield at some point -/
  seen : List String := []
  last : Game := default
  deriving Inhabited

/-- Random players at a table, and what was offered to a player who isn't allowed to see it. -/
def watched : Prog.Agent Game ((List Rng × Rng) × List String) := fun g q (s, bad) =>
  let (a, s) := table (fun _ => randomCore) g q s
  (a, s, bad ++ (q.blind g).map fun o => s!"{(g.obj o).card.name} is hidden, but offered: {reprStr q}")

/-- Play one random game. -/
def fuzzGame (seed : Nat) (players : Nat := 2) (fuel : Nat := 4000) (commander : Bool := false) :
    Report := Id.run do
  let mut r : Rng := { state := lcg (seed * 7919 + 13) }
  let mut decks : List (List Card × List Card) := []
  for _ in List.range players do
    let (d, r') := randomDeck r
    r := r'
    let legends := d.filter fun c => c.front.line.supertypes.contains .legendary
      && c.front.line.types.contains .creature
    decks := decks ++ [(d, if commander then legends.take 1 else [])]
  let total := (decks.map fun (d, c) => d.length + c.length).sum
  let mut g := Game.start decks { commander }
  let mut rep : Report := { seed }
  let mut rs : List Rng × Rng := ((List.range players).map fun p => { state := lcg (r.state + p) }, r)
  for i in List.range fuel do
    if g.stage == .over then break
    let (res, rs', blind) := g.tick.run watched (rs, [])
    rs := rs'
    match res with
    | .error e =>
      return { rep with problems := [s!"step {i}: stopped with {reprStr e}"], last := g, steps := i }
    | .ok g' =>
      let bad := invariants total g' ++ blind
      if !bad.isEmpty then
        return { rep with problems := bad.map (s!"step {i}, turn {g'.turn}, {reprStr g'.step}: " ++ ·)
                          last := g', steps := i }
      for o in g'.stack ++ g'.battlefield do
        let n := (g'.obj o).card.name
        if n != "" && !rep.seen.contains n then rep := { rep with seen := n :: rep.seen }
      g := g'
    rep := { rep with steps := i + 1 }
  return { rep with turns := g.turn, outcome := g.outcome, last := g }

end MTG.Test
