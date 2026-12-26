import MTG.Test.Fuzz

/-!
# Every card can be played

Each card of the sets that have been ported is put into a hand with plenty of mana and something for it to work on, then
played.  It must leave the hand and end up where the rules say, without breaking any invariant.
-/

namespace MTG.Test
open MTG.Cards

/-- A busy board, so that most spells have legal targets. -/
def busy (card : Card) : Game :=
  let lands := List.replicate 6 (named "Plains") ++ List.replicate 6 (named "Island") ++
    List.replicate 6 (named "Swamp") ++ List.replicate 6 (named "Mountain") ++
    List.replicate 6 (named "Forest")
  let yard := [named "Bear Cub", named "Opt", named "Dragon Fodder", named "Diregraf Ghoul",
    named "Goldvein Pick"]
  let me : Side := { field := lands ++ [named "Bear Cub", named "Swab Goblin", named "Goldvein Pick"]
                     hand := [card, named "Swamp", named "Bear Cub"], graveyard := yard
                     library := [named "Forest", named "Bear Cub", named "Opt", named "Goldvein Pick"] }
  let you : Side := { field := lands ++ [named "Diregraf Ghoul", named "Serra Angel",
                        named "Goldvein Pick", named "Kaito, Cunning Infiltrator", named "Pacifism"]
                      hand := [named "Opt", named "Raging Redcap"], graveyard := yard }
  let g := position [me, you]
  -- give the planeswalker loyalty, and tap and enchant things
  let fix (g : Game) (o : ObjId) : Game :=
    let ob := g.obj o
    if ob.card.name == "Kaito, Cunning Infiltrator" then
      g.modifyObj o fun ob => { ob with counters := [(.loyalty, 3)] }
    else if ob.card.name == "Diregraf Ghoul" then g.modifyObj o fun ob => { ob with tapped := true }
    else if ob.card.name == "Pacifism" then
      match g.battlefield.find? fun b => (g.obj b).card.name == "Diregraf Ghoul" with
      | some b => g.modifyObj o fun ob => { ob with attachedTo := some (.object b) }
      | none => g
    else g
  g.battlefield.foldl fix g

/-- Play one card; report what went wrong. -/
def playOne (card : Card) : List String := Id.run do
  let name := card.name
  let isLand := card.front.line.types.contains .land
  let g₀ := busy card
  let some it := (g₀.player 0).hand.head? | return ["no hand"]
  -- some spells need a spell to respond to, or an attacker
  let counters := ["Refute", "Essence Scatter", "An Offer You Can't Refuse", "Cancel", "Flashfreeze",
    "Negate", "Bolt Bend"]
  let combat := ["Joust Through", "Elspeth's Smite"]
  let script : List (List Say) :=
    if isLand then [[.play name]]
    else if counters.contains name then
      let bait := if name == "Negate" || name == "An Offer You Can't Refuse" || name == "Bolt Bend"
        then "Stab" else "Raging Redcap"
      [[.wait .main1, .cast bait], [.cast name]]
    else if combat.contains name then [[.attack ["Bear Cub"], .wait .declareAttackers, .cast name]]
    else [[.cast name]]
  -- for counterspells the other player holds the card
  let g₀ := if counters.contains name then
      let bait := if name == "Negate" || name == "An Offer You Can't Refuse" || name == "Bolt Bend"
        then named "Stab" else named "Raging Redcap"
      let g := busy bait
      let g := (g.newObj fun id => { id, owner := 1, controller := 1, zone := .hand, card }).1
      g
    else g₀
  let total := g₀.objs.size
  let mut g := g₀
  let mut st : Script := { lines := script ++ List.replicate (2 - script.length) [] }
  let mut problems : List String := []
  for _ in List.range 400 do
    let quiet := g.stack.isEmpty && g.pending.isEmpty && (g.stage matches .priority _ 0)
    if g.stage == .over || (quiet && st.lines.all (·.isEmpty)) then break
    match g.tick.run Script.agent st with
    | (.ok g', st') =>
      g := g'
      st := st'
      problems := invariants total g'
      if !problems.isEmpty then return problems
    | (.error e, _) => return [s!"stopped: {reprStr e}"]
  if st.lines.any (!·.isEmpty) then return ["couldn't be played"]
  if g.outcome.isSome then return []
  if counters.contains name then
    return if (g.player 1).hand.any fun o => (g.obj o).card.name == name then ["still in hand"] else []
  let now := (g.obj it).movedTo
  if now.isNone then return ["still in hand"]
  return []

def everyCard (part parts : Nat) : List (String × List String) :=
  (allCards.zipIdx.filter fun (_, i) => i % parts == part).filterMap fun (c, _) =>
    match playOne c with
    | [] => none
    | ps => some (c.name, ps)

/-- The invariants really do notice broken positions. -/
def corrupted : List (String × Bool) :=
  let g := (runScript (position [{ field := [named "Bear Cub"], hand := [named "Opt"] }, {}]) [[], []]).game
  let n := g.objs.size
  let caught (g : Game) := !(invariants n g).isEmpty
  let bear := g.battlefield.headD 0
  [ ("a sound position passes", (invariants n g).isEmpty),
    ("a vanished permanent is noticed", caught { g with battlefield := [] }),
    ("a duplicate is noticed", caught { g with exile := [bear] }),
    ("lethal damage is noticed", caught (g.modifyObj bear fun ob => { ob with damage := 2 })),
    ("a dead player is noticed", caught (g.modifyPlayer 1 fun p => { p with life := 0 })),
    ("an extra card is noticed", caught (g.newObj fun id =>
      { id, owner := 0, controller := 0, zone := .hand, card := named "Opt" }).1) ]

end MTG.Test
