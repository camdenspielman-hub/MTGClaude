import MTG.Sight
import MTG.Agent
import MTG.Cards.Prelude

/-!
# Test harness

A scenario puts cards into zones, gives each player a script, runs the engine and checks the result.
-/

namespace MTG.Test

/-- What one player starts a scenario with.  `field` permanents are not summoning sick. -/
structure Side where
  field : List Card := []
  hand : List Card := []
  graveyard : List Card := []
  library : List Card := []
  life : Int := 20
  deriving Inhabited

def basic (name : String) (t : LandType) : Card :=
  { front := { name, line := { types := [.land], supertypes := [.basic], subtypes := [.land t] } } }

def plains := basic "Plains" .plains
def island := basic "Island" .island
def swamp := basic "Swamp" .swamp
def mountain := basic "Mountain" .mountain
def forest := basic "Forest" .forest

/-- A vanilla creature. -/
def bear (name := "Bear") (p t : Int := 2) (ks : List Ability := []) : Card :=
  Cards.creature name [.generic 1, .colored .green]
    { types := [.creature], subtypes := [.creature .bear] } p t ks

/-- Player 0's precombat main phase on turn 5, with the given cards in place. -/
def position (sides : List Side) (format : Format := {}) : Game :=
  let g : Game := { format, players := (sides.map fun s =>
    ({ life := s.life, startingLife := 20 } : Player)).toArray }
  let g := sides.zipIdx.foldl (init := g) fun g (s, p) =>
    let put (z : ZoneKind) (cs : List Card) (g : Game) : Game := cs.foldl (init := g) fun g card =>
      (g.newObj fun id => { id, owner := p, controller := p, zone := z, card, timestamp := id
                            heldBy := p, sick := false }).1
    let filler := List.replicate (20 - s.library.length) (basic "Wastes" .plains)
    -- the first card listed ends up on top
    put .library (s.library ++ filler).reverse (put .graveyard s.graveyard (put .hand s.hand
      (put .battlefield s.field g)))
  { g with turn := 5, step := .main1, upcoming := turnSteps.drop 3, stage := .settle 0, clock := 1000 }

/-- What the scripts don't say, but the questions tell. -/
structure Watch where
  script : Script
  /-- what the player asked could see at each question that `Script.asked` counts -/
  views : List (Unit → Game) := []
  /-- questions that offered a card the player can't see -/
  blind : List String := []
  deriving Inhabited

/-- The scripted agent, watched. -/
def Watch.agent : Prog.Agent Game Watch := fun g q w =>
  let (a, script) := Script.agent g q w.script
  let views := if script.asked.length == w.script.asked.length then w.views else
    w.views ++ (q.who.map fun p _ => g.asSeenBy (g.decider p)).toList
  let blind := (q.blind g).map fun o => s!"{(g.obj o).card.name} is hidden, but offered"
  (a, { script, views, blind := w.blind ++ blind })

structure Result where
  game : Game
  left : List (List Say)
  /-- who had to choose something, in order -/
  asked : List PlayerId := []
  /-- what they saw at that time -/
  views : List (Unit → Game) := []
  error : Option String := none
  deriving Inhabited

/-- Run until the scripts are used up and nothing is on the stack, or `extra` holds. -/
def runScript (g : Game) (lines : List (List Say)) (lastTurn : Option Nat := none)
    (fuel : Nat := 3000) : Result :=
  let finish (g : Game) (w : Watch) (error : Option String := none) (left := w.script.lines) : Result :=
    { game := g, left, asked := w.script.asked, views := w.views, error := error.orElse fun _ => w.blind.head? }
  let rec go : Nat → Session → Watch → Result
    | 0, s, w => finish s.game w (some "out of fuel")
    | fuel + 1, s, w =>
      let g := s.game
      if g.stage == .over && s.suspended.isEmpty then finish g w else
      let quiet := g.stack.isEmpty && g.pending.isEmpty && match g.stage with
        | .priority _ 0 => true | _ => false
      if quiet && w.script.lines.all (·.isEmpty) then finish g w (left := []) else
      if lastTurn.any (g.turn > ·) then finish g w else
      match s.tick.run Watch.agent w with
      | (.ok s', w') => go fuel s' w'
      | (.error e, w') => finish g w' (some (reprStr e))
  go fuel { game := g } { script := { lines := lines ++ List.replicate (g.numPlayers - lines.length) [] } }

/-! ## Questions about the result -/

def Result.named (r : Result) (z : ZoneKind) (n : String) (p : Option PlayerId := none) : List ObjId :=
  let e := r.game.env
  let ids := match z with
    | .battlefield => e.visible .battlefield
    | z => r.game.zone z
  ids.filter fun o =>
    (if z == .library || z == .hand then (r.game.obj o).card.name else (e.chars o).name) == n &&
      p.all fun p => (if z == .battlefield then e.controller o else (r.game.obj o).owner) == p

def Result.count (r : Result) (z : ZoneKind) (n : String) (p : Option PlayerId := none) : Nat :=
  (r.named z n p).length

def Result.life (r : Result) (p : PlayerId) : Int := (r.game.player p).life
def Result.handSize (r : Result) (p : PlayerId) : Nat := (r.game.player p).hand.length

/-- Power and toughness of the first permanent with this name. -/
def Result.pt (r : Result) (n : String) : Option (Int × Int) :=
  (r.named .battlefield n).head?.bind fun o =>
    let c := r.game.env.chars o
    match c.power, c.toughness with | some p, some t => some (p, t) | _, _ => none

def Result.has (r : Result) (n : String) (k : KeywordKind) : Bool :=
  (r.named .battlefield n).head?.any fun o => (r.game.env.chars o).hasKeyword k

def Result.counters (r : Result) (n : String) (k : CounterKind) : Nat :=
  ((r.named .battlefield n).head?.map fun o => (r.game.obj o).counter k).getD 0

def Result.tapped (r : Result) (n : String) : Bool :=
  (r.named .battlefield n).head?.any fun o => (r.game.obj o).tapped

def Result.won (r : Result) (p : PlayerId) : Bool := r.game.outcome == some (.winner p)

/-- The cards in a zone as this player sees them; those that are hidden have no name. -/
def cardsSeen (view : Game) (z : ZoneKind) (owner : PlayerId) : List String :=
  ((view.zone z).filter fun o => (view.obj o).owner == owner).map fun o => (view.obj o).card.name

/-- What `p` knows about the cards in a zone at the end. -/
def Result.seenBy (r : Result) (p : PlayerId) (z : ZoneKind) (owner : PlayerId) : List String :=
  cardsSeen (r.game.asSeenBy p) z owner

structure Test where
  name : String
  start : Unit → Game
  script : List (List Say)
  checks : Result → List (String × Bool)
  /-- the script contains something that is supposed to be impossible, until turn 7 at least -/
  unfinished : Bool := false

def Test.result (t : Test) : Result := runScript (t.start ()) t.script (if t.unfinished then some 7 else none)

/-- Print every question that came up in a scenario, and its answer. -/
def Test.trace (t : Test) (fuel : Nat := 400) : IO Unit := do
  let mut s' : Session := { game := t.start () }
  let mut st : Script := { lines := t.script ++ List.replicate (s'.game.numPlayers - t.script.length) [] }
  for _ in List.range fuel do
    let g := s'.game
    if (g.stage == .over && s'.suspended.isEmpty) || (st.lines.all (·.isEmpty) && g.stack.isEmpty) then break
    let agent : Prog.Agent Game (Script × List String) := fun g q (s, l) =>
      let (a, s') := Script.agent g q s
      (a, (s', l ++ [q.describe g (Script.core g q s).1]))
    IO.println s!"-- turn {g.turn} {reprStr g.step} {reprStr g.stage}"
    let (r, (s, l)) := s'.tick.run agent (st, [])
    for x in l do IO.println s!"  {x}"
    st := s
    match r with
    | .ok g' => s' := g'
    | .error e => IO.println s!"stopped: {reprStr e}"; break

/-- Describe the position, for failed tests. -/
def Result.describe (r : Result) : String :=
  let g := r.game
  let e := g.env
  let perm (o : ObjId) := let c := e.chars o
    s!"{c.name}{match c.power, c.toughness with | some p, some t => s!" {p}/{t}" | _, _ => ""}{
      if (g.obj o).tapped then " (tapped)" else ""}"
  let side (p : PlayerId) :=
    s!"  P{p}: life {(g.player p).life}, hand {(g.player p).hand.map fun o => (g.obj o).card.name}, field {
      ((e.visible .battlefield).filter (e.controller · == p)).map perm}, graveyard {
      (g.player p).graveyard.map fun o => (g.obj o).card.name}"
  s!"  turn {g.turn}, {reprStr g.step}, stage {reprStr g.stage}, outcome {reprStr g.outcome}, stack {
    g.stack.map (nameOf g)}, exile {g.exile.map fun o => (g.obj o).card.name}, unused script {
    reprStr r.left}\n" ++ "\n".intercalate ((List.range g.numPlayers).map side)

def Test.run (t : Test) : IO Bool := do
  let r := t.result
  let mut bad := (t.checks r).filterMap fun (n, ok) => if ok then none else some n
  if let some e := r.error then bad := bad ++ [e]
  if r.left.any (!·.isEmpty) != t.unfinished then
    bad := bad ++ [if t.unfinished then "the impossible was possible" else "script not finished"]
  if bad.isEmpty then return true
  IO.println s!"FAIL {t.name}: {bad}\n{r.describe}"
  return false

end MTG.Test
