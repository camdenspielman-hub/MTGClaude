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
  -- seven cards, which is enough for threshold, among them a Hero and a Villain
  let yard := [named "Bear Cub", named "Opt", named "Dragon Fodder", named "Diregraf Ghoul",
    named "Goldvein Pick", named "Hero in Training", named "Agents of HYDRA"]
  let me : Side := { field := lands ++ [named "Bear Cub", named "Swab Goblin", named "Goldvein Pick"]
                     hand := [card, named "Swamp", named "Bear Cub", named "Changeling Wayfinder"], graveyard := yard
                     library := [named "Forest", named "Bear Cub", named "Opt", named "Goldvein Pick"] }
  let you : Side := { field := lands ++ [named "Diregraf Ghoul", named "Serra Angel",
                        named "Goldvein Pick", named "Kaito, Cunning Infiltrator", named "Pacifism",
                        named "Rogue's Passage"]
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

/-- What has to be going on for a card to be playable. -/
inductive Setting where
  /-- your main phase -/
  | calm
  /-- the other player has just cast this in theirs -/
  | answering (spell : String)
  /-- the same, but you pay the second of two costs that the card gives a choice of -/
  | answeringOtherwise (spell : String)
  /-- you've just cast this yourself -/
  | following (spell : String)
  /-- you are attacking -/
  | attacking

/-- Which part of a card is played. -/
inductive Part where
  | front
  /-- the adventure, or the other face of a modal double-faced card -/
  | other
  /-- the prepare spell of a creature that is on the battlefield and prepared (723) -/
  | prepared
  deriving BEq

/-- Play one card in one setting; report what went wrong. -/
def playIn (card : Card) (part : Part) (setting : Setting) : List String := Id.run do
  let name := card.name
  let isLand := card.front.line.types.contains .land
  let play : List Say := match part with
    | .front => [if isLand then .play name else .cast name]
    | .other => [.cast name 1]
    | .prepared => [.cast ((card.back.map (·.name)).getD "")]
  -- when answering, the other player has the turn and this one holds the card
  let mine := match setting with | .answering _ | .answeringOtherwise _ => 1 | _ => 0
  let g₀ := match setting with
    | .answering s | .answeringOtherwise s => busy (named s)
    | _ => busy card
  let g₀ := if mine == 1 then
      (g₀.newObj fun id => { id, owner := 1, controller := 1, zone := .hand, card }).1 else g₀
  let some it := (g₀.player mine).hand.find? fun o => (g₀.obj o).card.name == name | return ["no hand"]
  let g₀ := if part == .prepared then
      { (g₀.modifyObj it fun ob => { ob with zone := .battlefield, designations := ["prepared"] })
          with battlefield := it :: g₀.battlefield }.modifyPlayer mine fun p => { p with hand := p.hand.erase it }
    else g₀
  let script : List (List Say) := match setting with
    | .calm => [play, []]
    | .answering s => [[.wait .main1, .cast s], play]
    | .answeringOtherwise s => [[.wait .main1, .cast s], play ++ [.pick ["mode 1"]]]
    | .following s => [.cast s :: play, []]
    | .attacking => [.attack ["Bear Cub"] :: .wait .declareAttackers :: play, []]
  let total := g₀.objs.size
  let mut g := g₀
  let mut st : Script := { lines := script }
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
  if g.outcome.isNone && part != .prepared && (g.obj it).movedTo.isNone then return ["still in hand"]
  return []

/-- Play a card in the first setting that allows it. -/
def playOne (card : Card) : List String :=
  let settings : List Setting :=
    [.calm, .answering "Raging Redcap", .answering "Stab", .answering "Bear Cub", .attacking,
     .following "Bear Cub", .answeringOtherwise "Stab"]
  let try_ (part : Part) : List String :=
    (settings.foldl (init := (none : Option (List String))) fun found s => match found with
      | some ["couldn't be played"] | some ["still in hand"] | none => some (playIn card part s)
      | done => done).getD []
  try_ .front ++ match card.layout with
    | .adventure | .modalDoubleFaced => (try_ .other).map (s!"other face: {·}")
    | .preparation => (try_ .prepared).map (s!"prepare spell: {·}")
    | _ => []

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
