import MTG.Test.Made

/-!
# Choices made at the same time, and damage dealt to something else

Rules 101.4 (who chooses first) and 614.9 (redirection effects).
-/

namespace MTG.Test
open MTG MTG.Cards MTG.Test.Made
open Filter

private def ench (name : String) (as : List Ability) : Card :=
  card name [.generic 1] { types := [.enchantment] } as

/-- Something changes all damage that would be dealt to its controller. -/
private def changes (name : String) (c : DamageChange) : Card :=
  ench name [static (.replacement (.damage .any none (some .you) none c))]
/-- … or to creatures its controller controls. -/
private def guards (name : String) (c : DamageChange) : Card :=
  ench name [static (.replacement (.damage .any (some (.creature &&& .mine)) none none c))]

private def redirection : List Test :=
  let hero : Card := cr "Hero" 1 2 6 [static (.replacement (.damage .any none (some .you) none (.redirect (some .self) none)))]
  let deflect (c : DamageChange) (ts : List TargetSpec := []) : Card := instant "Deflect" 1 [spell (.replace (.damage .any none (some .you) none c) .endOfTurn) ts]
  [ k "damage dealt to a creature instead" [{ field := hero :: wastes 1, hand := [bolt] }, {}] [[.cast "Bolt", .pick ["player 0"]]] fun r =>
      [("not to the player", r.life 0 == 20), ("to the creature", (r.named .battlefield "Hero").map (fun o => (r.game.obj o).damage) == [3])],
    k "once the creature is gone, to the player again" [{ field := hero :: wastes 2, hand := [kill, bolt] }, {}] [[.cast "Kill", .pick ["Hero"], .resolve, .cast "Bolt", .pick ["player 0"]]] fun r => [("17", r.life 0 == 17)],
    k "the next 2 damage" [{ field := wastes 2 ++ [bear], hand := [deflect (.redirectNext 2 (some (.target 0)) none) [tgt .creature], bolt] }, {}]
      [[.cast "Deflect", .pick ["Bear"], .resolve, .cast "Bolt", .pick ["player 0"]]] fun r => [("1 got through", r.life 0 == 19), ("2 hit the Bear", r.count .graveyard "Bear" == 1)],
    k "the shield is used up" [{ field := wastes 3 ++ [cr "Ox" 1 1 9], hand := [deflect (.redirectNext 4 (some (.target 0)) none) [tgt .creature], bolt, bolt] }, {}]
      [[.cast "Deflect", .pick ["Ox"], .resolve, .cast "Bolt", .pick ["player 0"], .resolve, .cast "Bolt", .pick ["player 0"]]] fun r => [("4 of 6 were redirected", r.life 0 == 18)],
    k "the target of the shield has left" [{ field := wastes 3 ++ [bear], hand := [deflect (.redirectNext 2 (some (.target 0)) none) [tgt .creature], kill, bolt] }, {}]
      [[.cast "Deflect", .pick ["Bear"], .resolve, .cast "Kill", .pick ["Bear"], .resolve, .cast "Bolt", .pick ["player 0"]]] fun r => [("nothing is redirected", r.life 0 == 17)],
    k "to a player instead" [{ field := wastes 1, hand := [bolt] }, { field := [changes "Mirror" (.redirect none (some .opponents))] }] [[.cast "Bolt", .pick ["player 1"]]] fun r => [("back to player 0", r.life 0 == 17 && r.life 1 == 20)],
    k "a redirection applies once" [{ field := changes "Mirror" (.redirect none (some .opponents)) :: wastes 1, hand := [bolt] }, { field := [changes "Mirror" (.redirect none (some .opponents))] }]
      [[.cast "Bolt", .pick ["player 1"]]] fun r => [("there and back again", r.life 1 == 17 && r.life 0 == 20)],
    k "what protects the new recipient still works" [{ field := changes "Halo" .prevent :: wastes 1, hand := [bolt] }, { field := [changes "Mirror" (.redirect none (some .opponents))] }] [[.cast "Bolt", .pick ["player 1"]]] fun r => [("nobody is hurt", r.life 0 == 20 && r.life 1 == 20)],
    k "redirected combat damage is still combat damage" [{ field := [cr "Rat" 1 1 1 [kw .infect]] }, { field := [cr "Hero" 1 0 6 [static (.replacement (.damage .any none (some .you) none (.redirect (some .self) none)))]] }]
      [[.attack ["Rat"], .wait .main2]] fun r => [("a counter on Hero", r.counters "Hero" .m1m1 == 1), ("no poison", (r.game.player 1).counters.isEmpty)] ]

private def together : List Test :=
  let amp := changes "Amp" (.change (.plus 1))
  let double := changes "Double" (.change (.times 2))
  let quake : Card := sorcery "Quake" 1 [spell (.damage .self (some (field creature)) (some .opponents) 1)]
  let spark : Card := sorcery "Spark" 1 [burn 1]
  [ k "each player chooses in turn order" [{ field := wastes 1, hand := [spark] }, { field := [amp, double] }, { field := [amp, double] }]
      [[.cast "Spark"], [.pick ["Amp"]], [.pick ["Double"]]] fun r => [("player 1, then player 2", r.asked == [1, 2]), ("(1 + 1) × 2", r.life 1 == 16), ("1 × 2 + 1", r.life 2 == 17)],
    k "a later player's choice makes the active player choose" [{ field := amp :: double :: wastes 1, hand := [spark] }, { field := [changes "Mirror" (.redirect none (some .active)), amp] }, { field := [amp, double] }]
      [[.cast "Spark", .pick ["Amp"]], [.pick ["Mirror"]], [.pick ["Double"]]] fun r => [("the active player is next, then player 2", r.asked == [1, 0, 2]), ("life", [r.life 0, r.life 1, r.life 2] == [16, 20, 17])],
    k "… before that player's other choice" [{ field := amp :: double :: wastes 1, hand := [quake] }, { field := [cr "Ox" 1 1 9, guards "Horn" (.change (.plus 1)), guards "Drum" (.change (.times 2)), changes "Mirror" (.redirect none (some .active)), amp] }]
      [[.cast "Quake", .pick ["Double"]], [.pick ["player 1"], .pick ["Mirror"], .pick ["Drum"]]] fun r =>
        [("which first, Mirror, then player 0, then Ox", r.asked == [1, 1, 0, 1]), ("1 × 2 + 1 to player 0", r.life 0 == 17), ("1 × 2 + 1 to Ox", (r.named .battlefield "Ox").map (fun o => (r.game.obj o).damage) == [3])],
    k "tribute is somebody else's choice" [{ field := wastes 1, hand := [sorcery "Rise" 1 [spell (.toBattlefield (.all .graveyard creature))]] },
        { graveyard := [cr "Snake" 1 1 1 [kw .tribute 2]] }, { graveyard := [cr "Toad" 1 1 1 [kw .tribute 3]] }]
      [[.cast "Rise", .yes], [.pick ["player 0"], .no], [.pick ["player 1"]]] fun r => [("1 chooses 0, who answers, then 2 chooses 1, who answers", r.asked == [1, 0, 2, 1]),
        ("the Snake got them", r.pt "Snake" == some (3, 3)), ("the Toad didn't", r.pt "Toad" == some (1, 1))] ]

def orderTests : List Test := redirection ++ together

end MTG.Test
