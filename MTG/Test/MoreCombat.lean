import MTG.Test.Made

/-!
# Unusual combat

Banding, creatures that enter blocking, attacks that are redirected, trample over planeswalkers, and
spells that can be cast only at certain points of combat.
-/

namespace MTG.Test
open MTG MTG.Cards MTG.Test.Made
open Filter

private def ench (name : String) (as : List Ability) : Card :=
  card name [.generic 1] { types := [.enchantment] } as
private def made (name : String) (cost : Nat) (line : TypeLine) (as : List Ability) : Card :=
  { front := { name, manaCost := some [.generic cost], line, abilities := as } }
private def gain (n : Amount := 1) : Effect := .gainLife .you n
private def walkerCard (n : Nat) : Card := planeswalker "Walker" [.generic 3] { types := [.planeswalker] } n []
private def ready (name : String) (sides : List Side) (n : Nat) (script : List (List Say))
    (checks : Result → List (String × Bool)) (unfinished := false) : Test :=
  let adjust (g : Game) : Game := match g.battlefield.find? fun o => (g.obj o).card.name == "Walker" with
    | some o => g.modifyObj o fun ob => { ob with counters := [(.loyalty, n)] }
    | none => g
  { name, start := fun _ => adjust (position sides), script, checks, unfinished }

private def banding : List Test :=
  let knight := cr "Knight" 1 2 2 [kw .banding]
  let ox := cr "Ox" 1 3 3
  let wolf (n : String) := cr n 1 2 2 [] [.wolf]
  let alpha := cr "Alpha" 1 2 2 [kw .banding 0 [] (.tribe .wolf)] [.wolf]
  let wall := cr "Wall" 1 5 5
  [ k "a band is blocked together" [{ field := [knight, ox] }, { field := [wall] }]
      [[.attack ["Knight", "Ox"], .pick ["Knight", "Ox"], .num 5, .wait .main2], [.block [("Wall", "Ox")]]]
      fun r => [("no damage got through", r.life 1 == 20), ("both dealt damage", r.count .graveyard "Wall" == 1)],
    k "the active player divides damage dealt to a band" [{ field := [knight, ox] }, { field := [wall] }]
      [[.attack ["Knight", "Ox"], .pick ["Knight", "Ox"], .num 5, .wait .main2], [.block [("Wall", "Ox")]]]
      fun r => [("all to the Knight", r.count .graveyard "Knight" == 1 && r.count .battlefield "Ox" == 1)],
    k "without a band the others aren't blocked" [{ field := [knight, ox] }, { field := [wall] }]
      [[.attack ["Knight", "Ox"], .pick [], .wait .main2], [.block [("Wall", "Ox")]]] fun r => [("Knight hit", r.life 1 == 18)],
    k "two creatures without banding can't be banded" [{ field := [ox, cr "Cow" 1 3 3, knight] }, { field := [wall] }]
      [[.attack ["Ox", "Cow", "Knight"], .pick ["Ox", "Cow"], .wait .main2], [.block [("Wall", "Ox")]]] fun r => [("two hit", r.life 1 == 15)],
    k "bands with other Wolves" [{ field := [alpha, wolf "Gray", wolf "Brown"] }, { field := [cr "Wall" 1 0 9] }]
      [[.attack ["Alpha", "Gray", "Brown"], .pick ["Alpha", "Gray", "Brown"], .wait .main2], [.block [("Wall", "Gray")]]] fun r => [("all blocked", r.life 1 == 20)],
    k "a Wolf that bands with other Wolves doesn't band with an Ox" [{ field := [alpha, wolf "Gray", ox] }, { field := [cr "Wall" 1 0 9] }]
      [[.attack ["Alpha", "Gray", "Ox"], .pick ["Alpha", "Gray", "Ox"], .wait .main2], [.block [("Wall", "Gray")]]] fun r => [("only the Wolves form a band", r.life 1 == 17)],
    k "a band attacks one player" [{ field := [knight, ox] }, { field := [wall] }, {}]
      [[.attack ["Knight attacks player 1", "Ox attacks player 2"], .wait .main2], [.block [("Wall", "Knight")]]] fun r => [("no band", r.life 2 == 17)],
    k "the defending player divides damage dealt to blockers with banding" [{ field := [cr "Giant" 1 4 4] }, { field := [knight, cr "Page" 1 2 4] }]
      [[.attack ["Giant"], .wait .main2], [.block [("Knight", "Giant"), ("Page", "Giant")], .num 1]] fun r => [("nobody died", r.count .battlefield "Knight" == 1 && r.count .battlefield "Page" == 1)],
    k "one creature of a band becomes blocked by an effect" [{ field := [knight, ox, ench "Fog" [act [] (.becomeBlocked T) [tgt .attacking]]] }, {}]
      [[.attack ["Knight", "Ox"], .pick ["Knight", "Ox"], .wait .declareBlockers, .use "Fog", .pick ["Ox"], .wait .main2]] fun r => [("all blocked", r.life 1 == 20)] ]

private def blocking : List Test :=
  let ambush (which : Option Ref) (ts : List TargetSpec := []) : Card := instant "Ambush" 1
    [spell (.putOnto (.all .hand (.creature &&& .owned)) { blocking := some which }) ts]
  let turnBattle : Card := ench "War" [teamHas (.named "Guard") [.addTypes [.battle]]]
  let guard : Card := cr "Guard" 1 1 9
  [ k "a creature enters blocking" [{ field := [bear, ench "Horn" [whenever (.becomesBlocked .creature) (gain 5)]] }, { field := wastes 1, hand := [ambush none, guard] }]
      [[.attack ["Bear"], .wait .main2], [.wait .declareBlockers, .cast "Ambush"]] fun r => [("blocked", r.life 1 == 20), ("became blocked", r.life 0 == 25)],
    k "a creature that enters blocking never blocked" [{ field := [bear] }, { field := ench "Horn" [whenever (.blocks .creature) (gain 5)] :: wastes 1, hand := [ambush none, guard] }]
      [[.attack ["Bear"], .wait .main2], [.wait .declareBlockers, .cast "Ambush"]] fun r => [("no trigger", r.life 1 == 20)],
    k "a second blocker enters" [{ field := [cr "Giant" 1 4 9, ench "Horn" [whenever (.becomesBlocked .creature) (gain 5), whenever (.becomesBlockedBy .creature .creature) (gain 1)]] }, { field := bear :: wastes 1, hand := [ambush none, guard] }]
      [[.attack ["Giant"], .wait .main2], [.block [("Bear", "Giant")], .cast "Ambush"]] fun r => [("blocked once, by two creatures", r.life 0 == 27)],
    k "a creature that blocks two creatures" [{ field := [bear "A", bear "B"] }, { field := [cr "Guard" 1 1 9 [selfHas [.quality (.blocksAdditional 1)]], ench "Horn" [whenever (.blocks .creature) (gain 5), whenever (.blocksA .creature .creature) (gain 1)]] }]
      [[.attack ["A", "B"], .wait .main2], [.block [("Guard", "A"), ("Guard", "B")]]] fun r => [("once, and twice", r.life 1 == 27)],
    k "the attacker is attacking someone else" [{ field := [bear] }, {}, { field := wastes 1, hand := [ambush none, guard] }]
      [[.attack ["Bear attacks player 1"], .wait .main2], [], [.wait .declareBlockers, .cast "Ambush"]] fun r => [("not blocked", r.life 1 == 18), ("entered", r.count .battlefield "Guard" == 1)],
    k "a battle doesn't block" [{ field := [bear, turnBattle] }, { field := wastes 1, hand := [ambush none, guard] }]
      [[.attack ["Bear"], .wait .declareBlockers], [.wait .declareBlockers, .cast "Ambush"]] fun r => [("not blocking", r.game.combat.attackers.all (·.blockers.isEmpty))],
    k "attacking someone else instead" [{ field := [bear, ench "Lure" [act [] (.reselectAttack T) [tgt .attacking]]] }, {}, {}]
      [[.attack ["Bear attacks player 1"], .use "Lure", .pick ["Bear"], .pick ["Bear attacks player 2"], .wait .main2]] fun r => [("player 2 was hit", r.life 1 == 20 && r.life 2 == 18)] ]

private def overWalkers : List Test :=
  let super : Card := cr "Thrasher" 1 7 7 [kw .trample 1]
  [ ready "trample over planeswalkers" [{ field := [super] }, { field := [walkerCard 3] }] 3
      [[.attack ["Thrasher attacks Walker"], .num 4, .wait .main2]] fun r => [("the rest hit the player", r.life 1 == 16 && r.count .battlefield "Walker" == 0)],
    ready "ordinary trample doesn't go over planeswalkers" [{ field := [cr "Thrasher" 1 7 7 [kw .trample]] }, { field := [walkerCard 3] }] 3
      [[.attack ["Thrasher attacks Walker"], .wait .main2]] fun r => [("no damage", r.life 1 == 20)],
    ready "damage from other attackers counts" [{ field := [super, cr "Friend" 1 2 2] }, { field := [walkerCard 3] }] 3
      [[.attack ["Thrasher attacks Walker", "Friend attacks Walker"], .num 6, .wait .main2]] fun r => [("only one needed", r.life 1 == 14)],
    ready "the planeswalker has left combat" [{ field := super :: wastes 1, hand := [instant "Zap" 1 [spell (.destroy T) [tgt .planeswalker]]] }, { field := [walkerCard 3] }] 3
      [[.attack ["Thrasher attacks Walker"], .cast "Zap", .pick ["Walker"], .wait .main2]] fun r => [("the player instead", r.life 1 == 13)],
    ready "a planeswalker that changes controllers is no longer attacked" [{ field := bear :: wastes 1, hand := [instant "Steal" 1 [spell (.modify T [.control .you] .forever) [tgt .planeswalker]]] }, { field := [walkerCard 3] }] 3
      [[.attack ["Bear attacks Walker"], .cast "Steal", .pick ["Walker"], .wait .main2]] fun r => [("unharmed", r.counters "Walker" .loyalty == 3 && r.life 1 == 20)],
    ready "equip planeswalker" [{ field := [walkerCard 3, made "Gift" 1 { types := [.artifact], subtypes := [.artifact .equipment] } [kw .equip 1 (g 1), attachedGets 1 1 [.addTypes [.creature], .setPT (some 0) (some 1)]]] ++ wastes 1 }, {}] 3
      [[.use "Gift", .pick ["Walker"]]] fun r => [("attached", r.pt "Walker" == some (1, 2))] ]

private def timing : List Test :=
  let only (c : Cond) : Card := instant "Order" 1 [static .castOnly c, spell (gain 5)]
  let before (s : Step) := only (.combatTiming false true s)
  let after (s : Step) := only (.combatTiming true false s)
  let early : Card := instant "Early" 1 [spell (.ite .castAtSorceryTime (gain 1) (gain 5))]
  [ k "only before attackers are declared: too late" [{ field := bear :: wastes 1, hand := [before .declareAttackers] }, {}]
      [[.attack ["Bear"], .cast "Order", .wait .endStep]] fun r => [("not this turn", r.game.turn > 5)],
    k "only before attackers are declared: in time" [{ field := bear :: wastes 1, hand := [before .declareAttackers] }, {}]
      [[.wait .beginCombat, .cast "Order"]] fun r => [("cast", r.life 0 == 25)],
    k "only during combat after blockers are declared" [{ field := bear :: wastes 1, hand := [after .declareBlockers] }, {}]
      [[.attack ["Bear"], .cast "Order", .wait .combatDamage]] fun r => [("cast in the declare blockers step", r.life 0 == 25)],
    k "only during combat after blockers are declared, without attackers" [{ field := wastes 1, hand := [after .declareBlockers] }, {}]
      [[.cast "Order"]] (unfinished := true) fun r => [("never", r.life 0 == 20)],
    k "only before blockers are declared, without attackers" [{ field := wastes 1, hand := [before .declareBlockers] }, {}]
      [[.wait .endCombat, .cast "Order", .wait .endStep]] fun r => [("not this turn", r.game.turn > 5)],
    k "a point of the first combat phase only" [{ field := [bear] ++ wastes 2, hand := [sorcery "Again" 1 [spell (.extraCombat true)], before .combatDamage] }, {}]
      [[.attack ["Bear"], .wait .main2, .cast "Again", .wait .beginCombat, .cast "Order", .wait .endStep]] fun r => [("not in the second one", r.game.turn > 5)],
    k "after the upkeep step" [{ field := wastes 1, hand := [only (.afterStep .upkeep)] }, {}]
      [[.wait .endStep, .wait .upkeep, .cast "Order"]] fun r => [("in the draw step", r.game.step == .draw && r.life 0 == 25)],
    k "cast when a sorcery could have been cast" [{ field := wastes 1, hand := [early] }, {}] [[.cast "Early"]] fun r => [("yes", r.life 0 == 21)],
    k "cast when a sorcery couldn't have been cast" [{ field := wastes 1, hand := [early] }, {}] [[.wait .beginCombat, .cast "Early"]] fun r => [("no", r.life 0 == 25)] ]

private def attachments : List Test :=
  let ward' (n : Nat) : Card := made "Ward" 1 { types := [.enchantment], subtypes := [.enchantment .aura] } [.enchant .creature, attachedHas [.addAbility (.keyword { kind := .protection, quality := .enchantment, n })]]
  let rags : Card := made "Rags" 1 { types := [.enchantment], subtypes := [.enchantment .aura] } [.enchant .creature, attachedGets 1 1]
  let big : Card := made "Robes" 9 { types := [.enchantment], subtypes := [.enchantment .aura] } [.enchant .creature, attachedGets 5 5]
  let swap : Card := { rags with front.abilities := .keyword { kind := .auraSwap, cost := g 1 } :: rags.front.abilities }
  let sculptor : Card := cr "Beleren" 1 1 1 [kw .spaceSculptor, act [] (.chooseSector >> .putCounters it .p1p1 1)]
  let shield : Card := cr "Shy" 1 3 3 [.keyword { kind := .ward, cost := [.generic (.stat .power .self)] }]
  [ k "protection that removes the Aura that gives it" [{ field := bear :: wastes 1, hand := [ward' 0] }, {}] [[.cast "Ward", .pick ["Bear"]]] fun r => [("gone", r.count .graveyard "Ward" == 1)],
    k "protection that doesn't remove Auras" [{ field := bear :: wastes 2, hand := [rags, ward' 1] }, {}] [[.cast "Rags", .pick ["Bear"], .resolve, .cast "Ward", .pick ["Bear"]]]
      fun r => [("both stay", r.count .battlefield "Ward" == 1 && r.pt "Bear" == some (3, 3))],
    k "protection that doesn't remove this Aura" [{ field := bear :: wastes 2, hand := [rags, ward' 2] }, {}] [[.cast "Rags", .pick ["Bear"], .resolve, .cast "Ward", .pick ["Bear"]]]
      fun r => [("only this one stays", r.count .battlefield "Ward" == 1 && r.pt "Bear" == some (2, 2))],
    k "protection that doesn't remove what is attached already" [{ field := bear :: wastes 2, hand := [rags, ward' 3] }, {}] [[.cast "Rags", .pick ["Bear"], .resolve, .cast "Ward", .pick ["Bear"]]]
      fun r => [("both stay", r.count .battlefield "Ward" == 1 && r.pt "Bear" == some (3, 3))],
    k "aura swap" [{ field := bear :: wastes 2, hand := [swap, big] }, {}] [[.cast "Rags", .pick ["Bear"], .resolve, .use "Rags", .pick ["Robes"]]]
      fun r => [("exchanged", r.pt "Bear" == some (7, 7) && r.count .hand "Rags" == 1)],
    k "space sculptor" [{ field := [sculptor, bear "A"] }, { field := [bear "B", bear "C"] }]
      [[.pick ["alpha sector"], .pick ["beta sector"], .use "Beleren", .pick ["beta sector"]], [.pick ["beta sector"], .pick ["gamma sector"]]]
      fun r => [("the beta sector", r.counters "A" .p1p1 == 1 && r.counters "B" .p1p1 == 1 && r.counters "C" .p1p1 == 0)],
    k "sectors go away with the sculptor" [{ field := sculptor :: bear :: wastes 1, hand := [kill] }, {}]
      [[.pick ["alpha sector"], .pick ["beta sector"], .cast "Kill", .pick ["Beleren"]]] fun r => [("none left", r.game.battlefield.all fun o => (r.game.obj o).designations.isEmpty)],
    k "ward with X, paid" [{ field := wastes 4, hand := [kill] }, { field := [shield] }] [[.cast "Kill", .pick ["Shy"], .yes]] fun r => [("three more", r.count .graveyard "Shy" == 1)],
    k "ward with X, too expensive" [{ field := wastes 3, hand := [kill] }, { field := [shield] }] [[.cast "Kill", .pick ["Shy"], .yes]] fun r => [("countered", r.count .battlefield "Shy" == 1)],
    k "modular—sunburst" [{ field := [plains, island, forest], hand := [creature "Robot" [.generic 3] { types := [.artifact, .creature] } 0 0 [.keyword { kind := .modular, var := some .colorsSpent }]] }, {}]
      [[.cast "Robot"]] fun r => [("three counters", r.pt "Robot" == some (3, 3))] ]

def moreCombatTests : List Test := banding ++ blocking ++ overWalkers ++ timing ++ attachments

end MTG.Test
