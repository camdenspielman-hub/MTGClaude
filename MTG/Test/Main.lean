import MTG.Test.Harness
open MTG MTG.Test MTG.Cards

def bolt : Card := card "Bolt" (mana! "{R}") (types! "Instant") [spell (damageAny 3) [anyTarget]]
def growth : Card := card "Growth" (mana! "{G}") (types! "Instant") [spell (pump T 3 3) [tgt .creature]]

def basics : List Test := [
  { name := "bolt a player"
    result := fun _ => runScript (position [{ field := [mountain], hand := [bolt] }, {}])
      [[.cast "Bolt", .pick ["player 1"]]]
    checks := fun r => [("life", r.life 1 == 17), ("graveyard", r.count .graveyard "Bolt" == 1),
      ("land tapped", r.tapped "Mountain")] },
  { name := "growth saves a bolted bear"
    result := fun _ => runScript (position [{ field := [mountain], hand := [bolt] },
        { field := [bear, forest], hand := [growth] }])
      [[.cast "Bolt", .pick ["Bear"]], [.cast "Growth", .pick ["Bear"]]]
    checks := fun r => [("size", r.pt "Bear" == some (5, 5)), ("alive", r.count .battlefield "Bear" == 1)] },
  { name := "bolt kills a bear"
    result := fun _ => runScript (position [{ field := [mountain], hand := [bolt] }, { field := [bear] }])
      [[.cast "Bolt", .pick ["Bear"]]]
    checks := fun r => [("dead", r.count .graveyard "Bear" == 1)] },
  { name := "attack and next turn"
    result := fun _ => runScript (position [{ field := [bear] }, {}])
      [[.attack ["Bear"]], [.wait .main1 true]]
    checks := fun r => [("life", r.life 1 == 18), ("turn", r.game.turn == 6), ("drew", r.handSize 1 == 1)] },
  { name := "cast a creature"
    result := fun _ => runScript (position [{ field := [forest, forest], hand := [bear, forest] }, {}])
      [[.play "Forest", .cast "Bear"]]
    checks := fun r => [("bear", r.count .battlefield "Bear" == 1), ("hand", r.handSize 0 == 0)] } ]

def main : IO UInt32 := do
  let mut ok := 0
  for t in basics do if ← t.run then ok := ok + 1
  IO.println s!"{ok}/{basics.length} passed"
  return if ok == basics.length then 0 else 1
