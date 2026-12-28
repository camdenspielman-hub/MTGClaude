import MTG.Test.Made

/-!
# Scenarios for phrases that newer sets brought

Every phrase of the card language is used by some card, and each card has a scenario of its own.  These are
the cases that a single card doesn't show: several effects at once, things that leave, and what can't be done.
-/

namespace MTG.Test
open MTG.Cards Made

private def thing (name : String) (as : List Ability) (mv := 1) : Card :=
  card name [.generic mv] { types := [.enchantment] } as
private def blade : Card := card "Blade" [.generic 1]
  { types := [.artifact], subtypes := [.artifact .equipment] } [attachedGets 1 0, .equip [.generic 1]]
private def wrath : Card := sorcery "Wrath" 1 [spell (.destroy (field (.artifact ||| .creature)))]
private def walker (name : String) (n : Nat) (as : List Ability) : Card :=
  planeswalker name [.generic 1] { types := [.planeswalker], subtypes := [.planeswalker .jace] } n as
private def gear : Card := card "Gear" [.generic 1] { types := [.artifact] }
private def counterOn : Card := sorcery "Growth" 1 [spell (grow T) [tgt .creature]]

/-- Give the permanents with this name so many loyalty counters. -/
private def loyal (n : String) (count : Nat) (t : Test) : Test := { t with start := fun _ => adjust (t.start ()) }
where adjust (g : Game) : Game :=
  (g.battlefield.filter fun o => (g.obj o).card.name == n).foldl (init := g) fun g o =>
    g.modifyObj o fun ob => { ob with counters := [(.loyalty, count)] }

/-- What is known of something that has left, and since when an ability counts. -/
private def memoryTests : List Test :=
  let wake := thing "Wake" [whenever (.dies (.creature &&& .equipped)) (.gainLife .you 1)]
  let ones := static (.modify .creature [.setPT (some 1) (some 1)])
  [ k "an equipped creature dies" [{ field := [wake, blade, bear] ++ wastes 2, hand := [kill] }, {}]
      [[.use "Blade", .pick ["Bear"], .resolve, .cast "Kill", .pick ["Bear"]]] fun r => [("noticed", r.life 0 == 21)],
    k "an equipped creature dies with its Equipment" [{ field := [wake, blade, bear] ++ wastes 2, hand := [wrath] }, {}]
      [[.use "Blade", .pick ["Bear"], .resolve, .cast "Wrath"]] fun r => [("noticed", r.life 0 == 21), ("both gone", has r .graveyard "Blade")],
    k "an ability granted later counts from then" [{ field := [bear "Old", thing "Threes" [static (.modify .creature [.setPT (some 3) (some 3)])]] ++ wastes 1
                                                     hand := [sorcery "Teach" 1 [spell (gain T [.addAbility ones]) [tgt .creature]]] }, { field := [bear "Other"] }]
      [[.cast "Teach", .pick ["Old"]]] fun r => [("the newer one wins", r.pt "Other" == some (1, 1) && r.pt "Old" == some (1, 1))] ]

/-- Double-faced cards, tokens and how things enter. -/
private def enteringTests : List Test :=
  let day : Card := { front := (cr "Day" 1 1 1 [act (g 1) (.transform me)]).front
                      back := some (cr "Night" 3 3 3 [act (g 1) (.transform me)]).front, layout := .modalDoubleFaced }
  let dragon := tok "Dragon" [.red] [.dragon] 5 5
  let sum := sorcery "Hoard" 1 [spell (make 2 treasure >> make 1 (tok "Elf" [.green] [.elf] 1 1))]
  let twin := cr "Twin" 1 0 0 [static (.replacement (.entersAsCopy .creature [] [{ sameCounters := true }]))]
  let crypt := thing "Crypt" [whenever (.goes .creature (some .graveyard) none) (.gainLife .you 1)]
  let gate : Card := land "Gate" { types := [.land] } [entersTapped]
  [ k "a modal double-faced card that transforms" [{ field := day :: wastes 1 }, {}]
      [[.use "Day"]] fun r => [("other face", r.pt "Night" == some (3, 3))],
    k "its other face transforms back" [{ field := wastes 4, hand := [day] }, {}]
      [[.cast "Day" 1, .resolve, .use "Night"]] fun r => [("front face", r.pt "Day" == some (1, 1))],
    k "Treasures would be Dragons" [{ field := thing "Lair" [static (.replacement (.tokensAre .artifact dragon))] :: wastes 1, hand := [sum] }, {}]
      [[.cast "Hoard"]] fun r => [("two Dragons", r.count .battlefield "Dragon" == 2), ("no Treasure", !has r .battlefield "Treasure"), ("an Elf", r.count .battlefield "Elf" == 1)],
    k "a copy with the same counters" [{ field := bear :: wastes 2, hand := [counterOn, twin] }, {}]
      [[.cast "Growth", .pick ["Bear"], .resolve, .cast "Twin", .pick ["Bear"]]]
      fun r => [("two of them", r.count .battlefield "Bear" == 2), ("both 3/3", (r.named .battlefield "Bear").all fun o => (r.game.env.chars o).power == some 3)],
    k "lands enter untapped after all" [{ field := [thing "Sun" [static (.replacement (.entersUntapped (.land &&& .yours)))]], hand := [gate] }, {}]
      [[.play "Gate"]] fun r => [("untapped", has r .battlefield "Gate" && !r.tapped "Gate")],
    k "a quiet arrival" [{ field := [thing "Hush" [static (.quietArrival .creature)], thing "Moss" [landfall (.gainLife .you 5)]] ++ wastes 1
                           hand := [cr "Priest" 1 1 1 [etb (.gainLife .you 1)], gate] }, {}]
      [[.cast "Priest", .resolve, .play "Gate"]] fun r => [("only the land was noticed", r.life 0 == 25)],
    k "a quiet arrival from the graveyard" [
        { field := thing "Hush" [static (.quietArrival .creature)] :: crypt :: wastes 1, graveyard := [cr "Priest" 1 1 1 [etb (.gainLife .you 5)]],
          hand := [sorcery "Rise" 1 [spell (.toBattlefield T) [tgtIn .graveyard .creature]]] }, {}]
      [[.cast "Rise", .pick ["Priest"]]] fun r => [("it still left the graveyard", r.life 0 == 21)],
    k "first spell of the game" [{ field := wastes 2, hand := [cr "Early" 1 1 1 [etb (.gainLife .you 1) (cond := .firstSpellOfGame)], cr "Late" 1 1 1 [etb (.gainLife .you 5) (cond := .firstSpellOfGame)]] }, {}]
      [[.cast "Early", .resolve, .cast "Late"]] fun r => [("only the first", r.life 0 == 21)] ]

/-- Triggers, and what happens before or instead of something. -/
private def insteadTests : List Test :=
  let ward := thing "Ward" [static (.replacement (.notDestroyed (.mine &&& .withP1P1)
    (.removeCounters (.ref .event) .p1p1 (.counters .p1p1 .event) >> .heal (.ref .event))))]
  let poke (name : String) := bolt name 3
  let study := thing "Study" [static (.replacement (.first .connive .mine (.draw .you 1))), whenever (.does .you .connive) (.gainLife .you 1)]
  let heal := cr "Mender" 1 2 3 [static (.replacement (.damage .any (some .self) none none .healFirst))]
  [ k "not destroyed by damage" [{ field := [ward, bear] ++ wastes 3, hand := [counterOn, poke "Bolt", poke "Jolt"] }, {}]
      [[.cast "Growth", .pick ["Bear"], .resolve, .cast "Bolt", .pick ["Bear"], .resolve]]
      fun r => [("saved", r.pt "Bear" == some (2, 2)), ("healed", (r.named .battlefield "Bear").all fun o => (r.game.obj o).damage == 0)],
    k "only once" [{ field := [ward, bear] ++ wastes 3, hand := [counterOn, poke "Bolt", poke "Jolt"] }, {}]
      [[.cast "Growth", .pick ["Bear"], .resolve, .cast "Bolt", .pick ["Bear"], .resolve, .cast "Jolt", .pick ["Bear"]]]
      fun r => [("dead", has r .graveyard "Bear")],
    k "sacrifice isn't destruction" [{ field := [ward, bear] ++ wastes 2, hand := [counterOn, sorcery "Edict" 1 [spell (.sacrifice .you 1 .creature)]] }, {}]
      [[.cast "Growth", .pick ["Bear"], .resolve, .cast "Edict"]] fun r => [("dead", has r .graveyard "Bear")],
    k "something before conniving" [{ field := study :: doer "Crook" (Act.connive .self) :: wastes 1, library := [bolt, island] }, {}]
      [[.use "Crook", .pick ["Bolt"]]] fun r => [("drew twice", has r .hand "Island"), ("connived", r.pt "Crook" == some (3, 3) && r.life 0 == 21)],
    k "conniving 0" [{ field := study :: doer "Crook" (Act.connive .self 0) :: wastes 1, library := [bolt] }, {}]
      [[.use "Crook"]] fun r => [("nothing", r.handSize 0 == 0 && r.life 0 == 20)],
    k "an ability triggers again" [{ field := thing "Echo" [teamHas .mine [.quality .triggersAgain]] :: wastes 2
                                     hand := [cr "Monk" 1 1 1 [etb (.gainLife .you 1), dies (.gainLife .you 10)], kill] }, {}]
      [[.cast "Monk", .resolve, .cast "Kill", .pick ["Monk"]]] fun r => [("both twice", r.life 0 == 42)],
    k "damage heals first" [{ field := heal :: wastes 2, hand := [bolt "Bolt" 2, bolt "Jolt" 2] }, {}]
      [[.cast "Bolt", .pick ["Mender"], .resolve, .cast "Jolt", .pick ["Mender"]]]
      fun r => [("survives", has r .battlefield "Mender" && (r.named .battlefield "Mender").all fun o => (r.game.obj o).damage == 2)],
    k "more damage for each land" [{ field := thing "Forge" [static (.replacement (.damage .any none (some .opponents) none (.more (countField (.land &&& .yours)))))] :: wastes 3, hand := [bolt] }, {}]
      [[.cast "Bolt", .pick ["player 1"]]] fun r => [("3 + 3", r.life 1 == 14)],
    k "several sources deal damage" [{ field := [bear "Small" 2 2, bear "Large" 3 3] ++ wastes 1
                                       hand := [sorcery "Volley" 1 [spell (.damage (.target 0) none (some .opponents) (.stat .power .current)) [tgt .mine 2 2]]] }, {}]
      [[.cast "Volley", .pick ["Small", "Large"]]] fun r => [("2 + 3", r.life 1 == 15)],
    k "counters that you put" [{ field := [thing "Lab" [static (.replacement (.putCounters .creature none (.plus 1) .you))], bear] ++ wastes 1, hand := [counterOn] },
        { field := doer "Rival" (grow T) [tgt .creature] :: wastes 1 }]
      [[.cast "Growth", .pick ["Bear"]], [.wait .main2, .use "Rival", .pick ["Bear"]]] fun r => [("2 + 1", r.counters "Bear" .p1p1 == 3)],
    k "one more counter of each kind" [{ field := [cr "Pot" 1 1 1 [entersWith 1 (.named "charge"), entersWith 1]] ++ wastes 1, hand := [sorcery "Swell" 1 [spell (.addEachCounter T none) [tgt .creature]], cr "Pan" 0 1 1 [entersWith 1 (.named "charge"), entersWith 1]] }, {}]
      [[.cast "Pan", .resolve, .cast "Swell", .pick ["Pan"]]] fun r => [("two of each", r.counters "Pan" (.named "charge") == 2 && r.counters "Pan" .p1p1 == 2)],
    k "remove up to three counters" [{ field := wastes 1, hand := [cr "Pan" 0 1 1 [entersWith 2 (.named "charge"), entersWith 1], sorcery "Drain" 1 [spell (.removeAmong (field .creature) 0 3 >> .draw .you .thatMuch)]] }, {}]
      [[.cast "Pan", .resolve, .cast "Drain", .pick ["Pan"], .pick ["MTG.CounterKind.pt 1 1"], .pick ["Pan"], .pick [], .wait .main2]] fun r => [("two are left", r.counters "Pan" (.named "charge") == 1 && r.counters "Pan" .p1p1 == 0), ("drew two", r.handSize 0 == 2)] ]

/-- Casting, activating and paying. -/
private def payingTests : List Test :=
  let lamp (rider : ManaRider) : Card := card "Lamp" [.generic 1] { types := [.artifact] } [act [.tap] (.addMana (.exactly [.colorless]) rider)]
  let up := cr "Hero" 9 2 2 [.powerUp { cost := g 1, body := Body.of (grow me) }]
  let gift := sorcery "Gift" 0 [spell (.nextSpellFree .creature .endOfTurn)]
  let page (n : Nat) (name : String) := sorcery name n [burn n]
  let jace := walker "Jace" 3 [loyalty (-2) (.draw .you 1), loyalty 1 (.gainLife .you 5)]
  let ghost := cr "Ghost" 5 1 1 [.activated { cost := g 1, zone := .exile, body := Body.of (.toHand me) }]
  [ k "an ability that works in exile" [{ field := ghost :: wastes 2, hand := [sorcery "Banish" 1 [spell (.exile T) [tgt .creature]]] }, {}]
      [[.cast "Banish", .pick ["Ghost"], .resolve, .use "Ghost"]] fun r => [("back in hand", has r .hand "Ghost")],
    k "mana for creatures and power-up" [{ field := [lamp { onlyCast := some .creature, orKeyword := some .powerUp }, up] }, {}]
      [[.use "Hero"]] fun r => [("paid", r.pt "Hero" == some (3, 3))],
    k "… but not for other abilities" [{ field := [lamp { onlyCast := some .creature, orKeyword := some .powerUp }, doer "Healer" (.gainLife .you 1)] }, {}]
      [[.use "Healer", .wait .main2]] fun r => [("not paid", r.life 0 == 20)],
    k "mana not for artifacts" [{ field := [lamp { notCast := some .artifact }], hand := [gear] }, {}]
      [[.cast "Gear", .wait .main2]] fun r => [("not paid", has r .hand "Gear")],
    k "power-up only once" [{ field := up :: wastes 3 }, {}]
      [[.use "Hero", .resolve, .use "Hero"]] (unfinished := true) fun r => [("once", r.pt "Hero" == some (3, 3))],
    k "power-up once more" [{ field := thing "Pep" [static (.morePowerUps .mine)] :: up :: wastes 3 }, {}]
      [[.use "Hero", .resolve, .use "Hero", .resolve, .use "Hero"]] (unfinished := true) fun r => [("twice", r.pt "Hero" == some (4, 4))],
    k "the next creature is free" [{ field := wastes 1, hand := [gift, page 1 "Page", cr "Giant" 8 8 8, cr "Titan" 8 8 8] }, {}]
      [[.cast "Gift", .resolve, .cast "Page", .resolve, .cast "Giant" 1, .resolve, .cast "Titan" 1]] (unfinished := true)
      fun r => [("one Giant", has r .battlefield "Giant"), ("no Titan", has r .hand "Titan")],
    k "spells within a total" [{ field := wastes 1, hand := [sorcery "Capstone" 1 [spell (.castWithin (.all .graveyard .nonland) 4)]], graveyard := [page 3 "Three", page 2 "Two", page 1 "One"] }, {}]
      [[.cast "Capstone", .pick ["Three"], .pick ["Two", "One"]]] fun r => [("3 + 1", r.life 1 == 16)],
    k "two copies of a card" [{ field := wastes 1, hand := [sorcery "Echo" 1 [spell (.copyCards T 2 >> .castFree it 2) [tgtIn .graveyard .instant]]], graveyard := [bolt] }, {}]
      [[.cast "Echo", .pick ["Bolt"], .pick ["Bolt"], .pick ["player 1"], .pick ["Bolt"], .pick ["player 1"]]]
      fun r => [("6 damage", r.life 1 == 14), ("the card stays", r.count .graveyard "Bolt" == 1), ("no copies left", !has r .exile "Bolt")],
    loyal "Jace" 3 <| k "loyalty abilities at any time" [{ field := jace :: thing "Haste" [static (.player .you (.loyaltyAnyTime .planeswalker)), whenever (.does .you .useLoyalty) (.gainLife .you .eventAmount)] :: wastes 1 }, {}]
      [[.wait .upkeep, .use "Jace" 0]] fun r => [("used in the other player's turn", r.game.active == 1 && r.counters "Jace" .loyalty == 1), ("two counters", r.life 0 == 22)],
    k "something you can't sacrifice" [{ field := thing "Oath" [static (.player .you (.cantSacrifice .creature))] :: cr "Martyr" 1 1 1 [act [.sacrificeSelf] (.gainLife .you 1)] :: wastes 1
                                         hand := [sorcery "Edict" 1 [spell (.sacrifice .you 1 .creature)]] }, {}]
      [[.cast "Edict", .resolve, .use "Martyr"]] (unfinished := true) fun r => [("still there", has r .battlefield "Martyr" && r.life 0 == 20)],
    { name := "a creature from outside the game", checks := fun r => [("on the battlefield", has r .battlefield "Bear"), ("used up", ((r.game.player 0).outside).isEmpty)]
      script := [[.cast "Bear"]]
      start := fun _ => (position [{ field := thing "Wish" [static (.permission { zone := .outside, filter := .creature })] :: wastes 2 }, {}]).addOutside 0 bear } ]

/-- Targets, attacks and turns. -/
private def turnTests : List Test :=
  let shy := cr "Shy" 1 3 3 [selfHas [.quality .cantAttackAlone]]
  let guarded := walker "Jace" 5 [selfHas [.quality (.attackedByAtMost 1)]]
  let raid := sorcery "Raid" 3 [kw .sneak 0 (g 1), spell (.create .you 1 (tok "Imp" [.red] [.imp] 2 2) (tapped := true) (attacking := true))]
  let light := sorcery "Light" 1 [spell (.destroy T) [{ upTo 9 .creature with totalAtMost := some (.power, 4) }]]
  let up := cr "Hero" 9 2 2 [.powerUp { cost := g 1, body := Body.of (grow me) }]
  let lens := card "Lens" [.generic 1] { types := [.artifact] } [selfHas [.quality .mayStayTapped], act [.tap] (.modify T [.modPT 3 0] .whileSourceTapped) [tgt .creature]]
  let time (rule : Option Static) := sorcery (if rule.isSome then "Warp" else "Time") 1 [spell (match rule with | some r => .extraTurnWith .you r | none => .extraTurn .you)]
  [ k "a creature that can't attack alone" [{ field := [shy] }, {}]
      [[.attack ["Shy"], .wait .main2]] fun r => [("stayed home", r.life 1 == 20)],
    k "… with company" [{ field := [shy, bear] }, {}]
      [[.attack ["Shy", "Bear"], .wait .main2]] fun r => [("both attacked", r.life 1 == 15)],
    k "several targets within the total" [{ field := wastes 1, hand := [light] }, { field := [bear "Three" 3 3, bear "Two" 2 2, bear "Too" 2 2] }]
      [[.cast "Light", .pick ["Two"], .pick ["Too"]]] fun r => [("both", has r .graveyard "Two" && has r .graveyard "Too")],
    k "it doesn't have to attack alone" [{ field := [cr "Rash" 1 3 3 [selfHas [.quality .cantAttackAlone, .quality .mustAttack]]] }, {}]
      [[.wait .main2]] fun r => [("stayed home", r.life 1 == 20)],
    k "it has to attack with company" [{ field := [cr "Rash" 1 3 3 [selfHas [.quality .cantAttackAlone, .quality .mustAttack]], bear] }, {}]
      [[.attack ["Bear"], .attack ["Bear", "Rash"], .wait .main2]] fun r => [("both attacked", r.life 1 == 15)],
    loyal "Jace" 5 <| k "one attacker for a planeswalker" [{ field := [bear "A", bear "B"] }, { field := [guarded] }]
      [[.attack ["A attacks Jace", "B attacks Jace"], .attack ["A attacks Jace", "B"], .wait .main2]]
      fun r => [("one each", r.counters "Jace" .loyalty == 3 && r.life 1 == 18)],
    loyal "Jace" 5 <| k "tokens of a spell cast with sneak attack anyone" [{ field := bear :: wastes 1, hand := [raid] }, { field := [walker "Jace" 5 []] }]
      [[.attack ["Bear attacks Jace"], .wait .declareBlockers, .cast "Raid" 1, .pick ["player 1"], .wait .main2]]
      fun r => [("the player", r.life 1 == 18 && r.counters "Jace" .loyalty == 5), ("Bear is back", has r .hand "Bear")],
    loyal "Jace" 5 <| k "a creature cast with sneak attacks the same" [{ field := bear :: wastes 1, hand := [cr "Sly" 3 2 2 [kw .sneak 0 (g 1)]] }, { field := [walker "Jace" 5 []] }]
      [[.attack ["Bear attacks Jace"], .wait .declareBlockers, .cast "Sly" 1, .wait .main2]]
      fun r => [("Jace", r.life 1 == 20 && r.counters "Jace" .loyalty == 3)],
    k "total power of the targets" [{ field := wastes 1, hand := [light] }, { field := [bear "Three" 3 3, bear "Two" 2 2, bear "Too" 2 2] }]
      [[.cast "Light", .pick ["Three"], .pick ["Two"]]] (unfinished := true) fun r => [("only one fits", r.count .graveyard "Three" == 1 && has r .battlefield "Two" && has r .battlefield "Too")],
    k "the total grows" [{ field := wastes 1, hand := [light] }, { field := [bear "Two" 2 2, bear "Too" 2 2] ++ wastes 1, hand := [instant "Pump" 1 [spell (pump T 1 1) [tgt .creature]]] }]
      [[.cast "Light", .pick ["Two"], .pick ["Too"]], [.cast "Pump", .pick ["Two"]]] fun r => [("neither", has r .battlefield "Two" && has r .battlefield "Too")],
    k "as long as it stays tapped" [{ field := [lens, bear] }, {}]
      [[.use "Lens", .pick ["Bear"], .resolve, .pick ["Lens"], .wait .main1 true]]
      fun r => [("still tapped", r.tapped "Lens" && r.pt "Bear" == some (5, 2))],
    k "until it untaps" [{ field := [lens, bear] }, {}]
      [[.use "Lens", .pick ["Bear"], .resolve, .wait .beginCombat, .wait .main1 true]] fun r => [("over", !r.tapped "Lens" && r.pt "Bear" == some (2, 2))],
    k "a rule for one extra turn" [{ field := up :: wastes 3, hand := [time (some (.cantActivateKeyword .powerUp))] }, {}]
      [[.cast "Warp", .resolve, .wait .endStep, .wait .main1, .use "Hero"]]
      fun r => [("only when it was over", r.game.turn == 7 && r.pt "Hero" == some (3, 3))],
    k "… and not for a later one" [{ field := up :: wastes 4, hand := [time (some (.cantActivateKeyword .powerUp)), time none] }, {}]
      [[.cast "Warp", .resolve, .cast "Time", .resolve, .wait .endStep, .wait .main1, .use "Hero"]]
      fun r => [("used in the other extra turn", r.game.turn == 6 && r.pt "Hero" == some (3, 3))],
    k "alive with no life" [{ field := thing "Spite" [static (.player .you .survivesNoLife)] :: wastes 1, hand := [sorcery "Pain" 1 [spell (.loseLife .you 25)]] }, {}]
      [[.cast "Pain"]] fun r => [("still playing", r.game.outcome.isNone && r.life 0 == -5)],
    k "a larger hand" [{ field := [thing "Shelf" [static (.player .you (.maxHandSize 9))]], hand := List.replicate 11 island }, {}]
      [[.wait .upkeep]] fun r => [("nine cards", r.handSize 0 == 9)],
    loyal "Jace" 1 <| k "no loyalty left" [{ field := [walker "Jace" 1 [selfHas [.quality .survivesNoLoyalty], loyalty (-1) (.gainLife .you 1)]] }, {}]
      [[.use "Jace"]] fun r => [("still there", has r .battlefield "Jace" && r.counters "Jace" .loyalty == 0)],
    k "without the legend rule" [{ field := [thing "Hall" [static (.player .you .noLegendRule)], (creature "Thor" [] { supertypes := [.legendary], types := [.creature] } 5 5), (creature "Thor" [] { supertypes := [.legendary], types := [.creature] } 5 5)] }, {}]
      [[]] fun r => [("both stay", r.count .battlefield "Thor" == 2)] ]

def newWordTests : List Test := memoryTests ++ enteringTests ++ insteadTests ++ payingTests ++ turnTests

end MTG.Test
