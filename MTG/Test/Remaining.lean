import MTG.Test.Made

/-!
# The rest of the vocabulary

Words of the card language that no Foundations card and no other scenario uses, each in a scenario.
-/

namespace MTG.Test
open MTG MTG.Cards MTG.Test.Made
open Filter

private def ench (name : String) (as : List Ability) : Card :=
  card name [.generic 1] { types := [.enchantment] } as
private def aura (name : String) (as : List Ability) : Card :=
  card name [.generic 1] { types := [.enchantment], subtypes := [.enchantment .aura] } (.enchant .creature :: as)
private def gain (n : Amount := 1) : Effect := .gainLife .you n
private def lose (n : Amount := 1) : Effect := .loseLife .opponents n
/-- {0}: do something -/
private def lever (e : Effect) (ts : List TargetSpec := []) (name := "Lever") : Card := ench name [act [] e ts]
private def anyBear : List TargetSpec := [tgt .creature]
private def matching (r : Result) (f : Filter) : List String :=
  ((r.game.env.visible .battlefield).filter (r.game.env.sat f)).map fun o => (r.game.env.chars o).name

private def countersAndStats : List Test :=
  let put (c : CounterKind) (n : Nat := 1) : Card := lever (.putCounters T c n) [tgt .any] "Marker"
  let sword : Card := card "Sword" [.generic 1] { types := [.artifact], subtypes := [.artifact .equipment] } [.equip []]
  let battery : Card := lever (.playerCounters .you .energy 3) [] "Battery"
  let zap : Card := ench "Zap" [act [.energy 2] (lose 2)]
  let pulse : Card := sorcery "Pulse" 1 [spell .proliferate]
  [ k "a finality counter" [{ field := [put .finality, bear] ++ wastes 1, hand := [kill] }, {}] [[.use "Marker", .pick ["Bear"], .resolve, .cast "Kill", .pick ["Bear"]]] fun r => [("exiled", r.count .exile "Bear" == 1)],
    k "a hone counter" [{ field := [put .hone, sword, bear] }, {}] [[.use "Sword", .pick ["Bear"], .resolve, .use "Marker", .pick ["Sword"]]] fun r => [("3/2", r.pt "Bear" == some (3, 2))],
    k "energy" [{ field := [battery, zap] }, {}] [[.use "Battery", .resolve, .use "Zap", .resolve]] fun r => [("2 life", r.life 1 == 18), ("one left", (r.game.player 0).counters == [(.energy, 1)])],
    k "not enough energy" [{ field := [battery, zap] }, {}] [[.use "Battery", .resolve, .use "Zap", .resolve, .use "Zap"]] fun r => [("only once", r.life 1 == 18)],
    k "proliferate" [{ field := [put .p1p1, put .m1m1, bear, cr "Ox" 1 3 3, cr "Elk" 1 3 3] ++ wastes 1, hand := [pulse] }, { }] [[.use "Marker", .pick ["Bear"], .resolve, .use "Marker" 1, .pick ["Ox"], .resolve, .cast "Pulse", .pick ["Bear", "Ox"]]]
      fun r => [("another of each", r.pt "Bear" == some (4, 4) && r.pt "Ox" == some (1, 1)), ("nothing without counters", r.pt "Elk" == some (3, 3))],
    k "proliferating players" [{ field := [battery] ++ wastes 1, hand := [pulse] }, {}] [[.use "Battery", .resolve, .cast "Pulse", .pick ["player 0"]]] fun r => [("4 energy", (r.game.player 0).counters == [(.energy, 4)])],
    k "base power" [{ field := [bear, cr "Ox" 1 3 3, ench "Flag" [teamGets creature 2 0], lever (.destroy (field (.stat .basePower .eq 2)))] }, {}] [[.use "Lever"]] fun r => [("the Bear", r.count .graveyard "Bear" == 1 && r.count .battlefield "Ox" == 1)],
    k "not equal" [{ field := [bear, cr "Ox" 1 3 3, lever (.destroy (field (.creature &&& .stat .baseToughness .ne 2)))] }, {}] [[.use "Lever"]] fun r => [("not the Bear", r.count .graveyard "Ox" == 1 && r.count .battlefield "Bear" == 1)] ]

private def amounts : List Test :=
  let tally (n : Amount) : Card := lever (gain n) [] "Tally"
  let zap : Card := instant "Zap" 1 [spell (damageAny 1) [anyTarget]]
  let nothing : Card := sorcery "Nothing" 2 [spell .skip]
  let kicked : Card := card "Kick" [.generic 1] { types := [.sorcery] } [.multikicker [.generic 1], spell (gain (.timesKicked))]
  let two (n : Nat) : List ManaSymbol := List.replicate n (.colored .green)
  let elf : Card := MTG.Cards.creature "Elf" (.colored .white :: two 2) { types := [.creature], subtypes := [.creature .elf] } 1 1
  [ k "instants and sorceries cast this turn" [{ field := tally (.thisTurn .instantsAndSorceriesCast .you) :: wastes 4, hand := [zap, nothing, bear] }, {}] [[.cast "Zap", .pick ["player 1"], .resolve, .cast "Nothing", .resolve, .use "Tally"]] fun r => [("2", r.life 0 == 22)],
    k "lands played this turn" [{ field := [tally (.thisTurn .landsPlayed .you)], hand := [forest] }, {}] [[.play "Forest", .use "Tally"]] fun r => [("1", r.life 0 == 21)],
    k "times descended" [{ field := tally (.thisTurn .descended .you) :: bear :: wastes 2, hand := [kill, nothing] }, {}] [[.cast "Kill", .pick ["Bear"], .resolve, .use "Tally"]] fun r => [("only permanent cards", r.life 0 == 21)],
    k "crimes" [{ field := tally (.thisTurn .crimes .you) :: wastes 2, hand := [zap, zap] }, {}] [[.cast "Zap", .pick ["player 1"], .resolve, .cast "Zap", .pick ["player 0"], .resolve, .use "Tally"]] fun r => [("one crime", r.life 0 == 20)],
    k "mana spent on spells" [{ field := tally (.thisTurn .manaOnSpells .you) :: wastes 3, hand := [zap, nothing] }, {}] [[.cast "Zap", .pick ["player 1"], .resolve, .cast "Nothing", .resolve, .use "Tally"]] fun r => [("3", r.life 0 == 23)],
    k "radiation" [{ field := [tally (.thisTurn .lostToRadiation .you), lever (.playerCounters .you .rad 2 >> .radiation)], library := [bolt, forest] }, {}] [[.use "Lever", .resolve, .use "Tally"]]
      fun r => [("one life lost for the nonland card, and gained", r.life 0 == 20), ("two cards milled", r.count .graveyard "Bolt" == 1 && r.count .graveyard "Forest" == 1), ("one counter left", (r.game.player 0).counters == [(.rad, 1)])],
    k "mana spent to cast it" [{ field := wastes 3, hand := [sorcery "Meter" 3 [spell (gain .manaSpent)]] }, {}] [[.cast "Meter"]] fun r => [("3", r.life 0 == 23)],
    k "creatures that died this turn" [{ field := tally .creaturesDiedThisTurn :: bear :: cr "Ox" 1 3 3 :: lever (.destroy (field creature)) :: [] }, {}] [[.use "Lever", .resolve, .use "Tally"]] fun r => [("2", r.life 0 == 22)],
    k "multikicker" [{ field := wastes 3, hand := [kicked] }, {}] [[.cast "Kick", .num 2]] fun r => [("kicked twice", r.life 0 == 22)],
    k "devotion" [{ field := [tally (.devotion [.green]), elf, bear] }, {}] [[.use "Tally"]] fun r => [("3", r.life 0 == 23)],
    k "devotion to two colors" [{ field := [tally (.devotion [.green, .white]), elf, bear] }, {}] [[.use "Tally"]] fun r => [("4", r.life 0 == 24)],
    k "domain" [{ field := [tally (.domain .you), forest, forest, island, swamp] }, {}] [[.use "Tally"]] fun r => [("3", r.life 0 == 23)],
    k "party" [{ field := [tally (.party .you), cr "A" 1 1 1 [] [.cleric], cr "B" 1 1 1 [] [.cleric, .wizard], cr "C" 1 1 1 [] [.cleric]] }, {}] [[.use "Tally"]] fun r => [("2", r.life 0 == 22)],
    k "a difference" [{ field := [tally (.sub 5 (countField creature)), bear, bear] }, {}] [[.use "Tally"]] fun r => [("3", r.life 0 == 23)] ]

private def conditions : List Test :=
  let swordOf : Card := card "Sword" [.generic 1] { types := [.artifact], subtypes := [.artifact .equipment] } [.equip [], attachedHas [.modPT 1 1]]
  let gold : Card := MTG.Cards.creature "Gold" [.colored .red, .colored .green] { types := [.creature] } 2 2
  let king : Card := MTG.Cards.creature "King" [.generic 1] { types := [.creature], supertypes := [.legendary] } 2 2
  let blessing : Card := aura "Blessing" []
  let look (name : String) (sides : List Side) (script : List (List Say)) (f : Filter) (want : List String) : Test :=
    k name sides script fun r => [(s!"{want}, not {matching r f}", matching r f == want)]
  [ k "during combat" [{ field := [ench "Drum" [act [] (gain 5)], ench "Horn" [static (.modify creature [.modPT 1 0]) .duringCombat], bear] }, {}] [[.attack ["Bear"], .wait .endCombat]] fun r => [("3 damage", r.life 1 == 17)],
    k "as long as it's day" [{ field := [lever (.setDay false), ench "Sun" [teamGets creature 1 1 [] .day], bear] }, {}] [[.use "Lever"]] fun r => [("3/3", r.pt "Bear" == some (3, 3))],
    k "a target that's still legal" [{ field := bear :: cr "Ox" 1 3 3 :: wastes 3, hand := [kill, instant "Pair" 1 [spell (.whenC (.targetLegal 0) (gain 1) >> .whenC (.targetLegal 1) (gain 10)) [tgt creature, tgt creature]]] }, {}]
      [[.cast "Pair", .pick ["Bear"], .pick ["Ox"], .cast "Kill", .pick ["Bear"]]] fun r => [("only the second", r.life 0 == 30)],
    look "multicolored" [{ field := [gold, bear] }, {}] [] .multicolored ["Gold"],
    look "modified" [{ field := [bear, king, gold, swordOf, lever (.putCounters T .p1p1 1) anyBear] ++ wastes 1, hand := [blessing] }, {}] [[.use "Sword", .pick ["Bear"], .resolve, .use "Lever", .pick ["King"]]] .modified ["Bear", "King"],
    look "enchanted" [{ field := [bear, king] ++ wastes 1, hand := [blessing] }, {}] [[.cast "Blessing", .pick ["King"]]] .enchanted ["King"],
    look "equipped" [{ field := [bear, king, swordOf] }, {}] [[.use "Sword", .pick ["King"]]] .equipped ["King"],
    look "with a counter of any kind" [{ field := [bear, king, lever (.putCounters T .stun 1) anyBear] }, {}] [[.use "Lever", .pick ["Bear"]]] .anyCounter ["Bear"],
    look "historic" [{ field := [bear, king, swordOf] }, {}] [] .historic ["King", "Sword"],
    look "cast by a player" [{ field := king :: wastes 1, hand := [cr "Fox" 1 2 2] }, {}] [[.cast "Fox"]] (.wasCastBy .you) ["Fox"],
    k "sharing a creature type" [{ field := [cr "Gob" 1 1 1 [act [] (.destroy (field (.creature &&& .sharesTypeWith .self &&& other)))] [.goblin], cr "Mogg" 1 1 1 [] [.goblin, .warrior], bear] }, {}] [[.use "Gob"]] fun r => [("Mogg", r.count .graveyard "Mogg" == 1 && r.count .battlefield "Bear" == 1)],
    k "dealt combat damage to a player" [{ field := [bear, cr "Ox" 1 3 3, lever (.untap (field .hitPlayerThisTurn))] }, { field := [cr "Wall" 1 0 5] }] [[.attack ["Bear", "Ox"], .wait .main2, .use "Lever"], [.block [("Wall", "Ox")]]] fun r => [("the Bear untapped", !r.tapped "Bear" && r.tapped "Ox")],
    k "a blocked creature" [{ field := [bear, cr "Ox" 1 3 3, lever (.toHand (field .blocked))] }, { field := [cr "Wall" 1 0 5] }] [[.attack ["Bear", "Ox"], .wait .declareBlockers, .use "Lever", .wait .main2], [.block [("Wall", "Ox")]]] fun r => [("the Ox", r.count .hand "Ox" == 1 && r.life 1 == 18)],
    k "attacking alone" [{ field := [bear, cr "Ox" 1 3 3, ench "Duel" [teamGets .attackingAlone 5 0]] }, {}, {}] [[.attack ["Bear attacks player 1", "Ox attacks player 2"], .wait .main2]] fun r => [("both do", r.life 1 == 13 && r.life 2 == 12)],
    k "not attacking alone" [{ field := [bear, cr "Ox" 1 3 3, ench "Duel" [teamGets .attackingAlone 5 0]] }, {}, {}] [[.attack ["Bear attacks player 1", "Ox attacks player 1"], .wait .main2]] fun r => [("neither does", r.life 1 == 15)],
    { name := "a commander on the battlefield", start := fun _ => let g := position [{ field := [bear, king] }, {}]; { g with objs := g.objs.map fun ob => { ob with isCommander := ob.card.front.name == "King" } }
      script := [], checks := fun r => [("the King", matching r .commander == ["King"])] } ]

private def costs : List Test :=
  let walker (as : List Ability) : Game → Game := fun g =>
    (g.newObj fun id => { id, owner := 0, controller := 0, zone := .battlefield, card := planeswalker "Jace" [.generic 1] { types := [.planeswalker] } 5 as, counters := [(.loyalty, 5)], timestamp := 1 }).1
  let commands (kd : KeywordKind) : Card := card "Commands" [.generic 1] { types := [.sorcery] } [kw kd, spellModes [{ effect := gain 1, cost := g 1 }, { effect := gain 10, cost := g 2 }] 1 (if kd == .spree then 2 else 1)]
  [ { name := "minus X loyalty", start := fun _ => walker [.activated { cost := [.loyaltyMinusX], body := Body.of (lose .x) }] (position [{}, {}]), script := [[.use "Jace", .num 3]]
      checks := fun r => [("3 life", r.life 1 == 17), ("2 loyalty", r.counters "Jace" .loyalty == 2)] },
    k "putting counters on a creature as a cost" [{ field := [bear, ench "Rot" [act [.putCountersOnOne .m1m1 1 creature] (gain 3)]] }, {}] [[.use "Rot"]] fun r => [("paid", r.pt "Bear" == some (1, 1) && r.life 0 == 23)],
    k "two costs as one choice" [{ field := [bear, ench "Altar" [act [.either (.both (.life 3) (.discard 1 .any)) (.sacrifice 1 creature)] (gain 10)]], hand := [bolt] }, {}] [[.use "Altar"]] fun r => [("life and a card", r.life 0 == 27 && r.count .graveyard "Bolt" == 1 || r.life 0 == 30 && r.count .graveyard "Bear" == 1)],
    k "spells cost more" [{ field := [ench "Tax" [static (.spellCost .each .any (.more 1))]] ++ wastes 2, hand := [bolt] }, {}] [[.cast "Bolt", .pick ["player 1"]]] fun r => [("two mana", r.life 1 == 17 && (r.named .battlefield "Forest").all fun o => (r.game.obj o).tapped)],
    k "… too much" [{ field := [ench "Tax" [static (.spellCost .each .any (.more 1))]] ++ wastes 1, hand := [bolt] }, {}] [[.cast "Bolt"]] fun r => [("not cast", r.life 1 == 20 && r.count .hand "Bolt" == 1)],
    k "spree" [{ field := wastes 4, hand := [commands .spree] }, {}] [[.cast "Commands", .pick ["mode 0", "mode 1"]]] fun r => [("both", r.life 0 == 31), ("four mana", (r.named .battlefield "Forest").all fun o => (r.game.obj o).tapped)],
    k "tiered" [{ field := wastes 4, hand := [commands .tiered] }, {}] [[.cast "Commands", .pick ["mode 1"]]] fun r => [("three mana", r.life 0 == 30 && ((r.named .battlefield "Forest").filter fun o => (r.game.obj o).tapped).length == 3)],
    k "cleave" [{ field := bear :: wastes 3, hand := [card "Cleaver" [.generic 1] { types := [.sorcery] } (Ability.altText .cleave (g 3) { targets := [tgt (.creature &&& .colorless)], effect := .destroy T } { targets := [tgt creature], effect := .destroy T })] }, {}] [[.cast "Cleaver" 1, .pick ["Bear"]]] fun r => [("without the word in brackets", r.count .graveyard "Bear" == 1 && (r.named .battlefield "Forest").all fun o => (r.game.obj o).tapped)],
    k "without cleave" [{ field := bear :: wastes 3, hand := [card "Cleaver" [.generic 1] { types := [.sorcery] } (Ability.altText .cleave (g 3) { targets := [tgt (.creature &&& .colorless)], effect := .destroy T } { targets := [tgt creature], effect := .destroy T })] }, {}] [[.cast "Cleaver", .pick ["Bear"]]] (unfinished := true) fun r => [("no legal target", r.count .battlefield "Bear" == 1)],
    k "in the same sector" [{ field := [cr "Beleren" 1 1 1 [kw .spaceSculptor, act [] (.putCounters (field (.creature &&& .sameSector .self)) .p1p1 1)], bear "A", bear "B"] }, {}]
      [[.pick ["alpha sector"], .pick ["alpha sector"], .pick ["beta sector"], .use "Beleren"]] fun r => [("Beleren and A", r.counters "Beleren" .p1p1 == 1 && r.counters "A" .p1p1 == 1 && r.counters "B" .p1p1 == 0)],
    k "devoid" [{ field := [{ (bear "Void") with front := { (bear "Void").front with abilities := [kw .devoid] } }] }, {}] [] fun r => [("colorless", matching r (.creature &&& .colorless) == ["Void"])] ]

private def triggers : List Test :=
  let bell (t : Trigger) (n : Amount := 1) : Card := ench "Bell" [whenever t (gain n)]
  let door : Card := { front := { name := "Dawn", manaCost := some [.generic 1], power := some 1, toughness := some 1, line := { types := [.creature] } }
                       back := some { name := "Dusk", power := some 4, toughness := some 4, line := { types := [.creature] }, abilities := [static (.replacement (.asTransforms .color)), static (.modifySelf [.isChosenColor])] }, layout := .transforming }
  [ k "put into a graveyard from anywhere" [{ field := bell (.putIntoGraveyard .any none) :: wastes 1, hand := [bolt] }, {}] [[.cast "Bolt", .pick ["player 1"]]] fun r => [("once", r.life 0 == 21)],
    k "put into a graveyard from a library" [{ field := bell (.putIntoGraveyard creature (some .library)) :: lever (.mill .you 2) :: wastes 1, hand := [kill], library := [bear, bolt] }, { field := [cr "Ox" 1 1 1] }] [[.use "Lever", .resolve, .cast "Kill", .pick ["Ox"]]] fun r => [("once", r.life 0 == 21)],
    k "whenever you scry" [{ field := [bell (.scries .you), lever (.scry 2)] }, {}] [[.use "Lever"]] fun r => [("once", r.life 0 == 21)],
    k "whenever you surveil" [{ field := [bell (.surveils .you), lever (.surveil 2)] }, {}] [[.use "Lever"]] fun r => [("once", r.life 0 == 21)],
    k "when you cycle this" [{ field := wastes 1, hand := [cr "Loris" 5 5 5 [.cycling [.generic 1], .triggered { event := .cycles .self, body := Body.of (gain 4), zones := [.graveyard] }]] }, {}] [[.use "Loris"]] fun r => [("4 life and a card", r.life 0 == 24 && r.handSize 0 == 1)],
    k "whenever this transforms" [{ field := [bell (.transforms creature), door, lever (.transform (field (.named "Dawn")))] }, {}] [[.use "Lever", .pick ["red"]]] fun r => [("triggered", r.life 0 == 21), ("transformed", matching r .transformed == ["Dusk"]), ("the color chosen as it transformed", matching r (.color .red) == ["Dusk"])],
    k "whenever you play a land" [{ field := [bell (.playsLand .you)], hand := [forest] }, {}] [[.play "Forest"]] fun r => [("once", r.life 0 == 21)],
    k "whenever a player loses the game" [{ field := [bell (.losesGame .each), lever (.loseGame (.target 0)) [{ players := some .each }]] }, {}, {}] [[.use "Lever", .pick ["player 2"]]] fun r => [("once", r.life 0 == 21 && r.game.outcome.isNone)],
    k "blocking two" [{ field := [bear, cr "Ox" 1 3 3, ench "Bell" [whenever (.blocksNumber creature .ge 2) (gain 1)]] }, { field := [cr "Wall" 1 0 9 [static (.modifySelf [.quality (.blocksAdditional 1)])]] }] [[.attack ["Bear", "Ox"], .wait .main2], [.block [("Wall", "Bear"), ("Wall", "Ox")]]] fun r => [("once", r.life 0 == 21)],
    k "losing a coin flip" [{ field := [ench "Bell" [whenever (.does .you .loseFlip) (gain 1)], lever (.flipCoin .skip .skip)] }, {}] [[.use "Lever"]] fun r => [("lost", r.life 0 == 21)] ]

private def limits : List Test :=
  let gets (q : Quality) : Card := ench "Law" [teamHas creature [.quality q]]
  let regrow : Card := cr "Troll" 1 2 2 [act [] (.regenerate (.ref .self))]
  let monarch : Card := lever (.becomeMonarch .you) [] "Crown"
  [ k "must attack a player" [{ field := [bear, gets (.mustAttackPlayer 2)] }, {}, {}] [[.attack ["Bear attacks player 2"], .wait .main2]] fun r => [("attacked them", r.life 2 == 18)],
    k "goaded" [{ field := [lever (.goad T) anyBear] }, { field := [bear] }, {}] [[.use "Lever", .pick ["Bear"]], [.wait .declareAttackers true, .attack ["Bear attacks player 2"], .wait .main2]] fun r => [("not the one who goaded it", r.life 0 == 20 && r.life 2 == 18)],
    k "can't untap" [{ field := [bear, gets .cantUntap, lever (.tap T >> .untap T) anyBear] }, {}] [[.use "Lever", .pick ["Bear"]]] fun r => [("still tapped", r.tapped "Bear")],
    k "regenerate" [{ field := regrow :: wastes 1, hand := [kill] }, {}] [[.use "Troll", .resolve, .cast "Kill", .pick ["Troll"]]] fun r => [("tapped instead", r.count .battlefield "Troll" == 1 && r.tapped "Troll")],
    k "… only once" [{ field := regrow :: wastes 2, hand := [kill, kill] }, {}] [[.use "Troll", .resolve, .cast "Kill", .pick ["Troll"], .resolve, .cast "Kill", .pick ["Troll"]]] fun r => [("destroyed", r.count .graveyard "Troll" == 1)],
    k "can't be regenerated" [{ field := regrow :: gets .cantBeRegenerated :: wastes 1, hand := [kill] }, {}] [[.use "Troll", .resolve, .cast "Kill", .pick ["Troll"]]] fun r => [("destroyed", r.count .graveyard "Troll" == 1)],
    k "it always regenerates" [{ field := [cr "Hydra" 1 2 2 [static (.replacement .regenerate)]] ++ wastes 2, hand := [kill, kill] }, {}] [[.cast "Kill", .pick ["Hydra"], .resolve, .cast "Kill", .pick ["Hydra"]]] fun r => [("still there", r.count .battlefield "Hydra" == 1)],
    k "can't draw" [{ field := [ench "Lock" [static (.player .each .cantDraw)], lever (.draw .you 3)] }, {}] [[.use "Lever"]] fun r => [("no cards", r.handSize 0 == 0)],
    k "skipping a step" [{ field := [ench "Haste" [static (.player .each (.skips .draw))]] }, {}] [[.wait .main1 true], []] fun r => [("no draws", r.game.turn == 5 && r.handSize 0 == 0)],
    k "skipping the opponent's draw step" [{ field := [ench "Haste" [static (.player .each (.skips .draw))]] }, {}] [[.wait .endCombat, .wait .main1], []] fun r => [("no card", r.game.turn == 6 && r.handSize 1 == 0)],
    k "the monarch draws a card" [{ field := [monarch] }, {}] [[.use "Crown", .wait .upkeep]] fun r => [("one card", r.handSize 0 == 1 && r.game.monarch == some 0)],
    k "the monarch is dethroned" [{ field := [monarch] }, { field := [bear] }] [[.use "Crown"], [.wait .declareAttackers true, .attack ["Bear"], .wait .main2]] fun r => [("player 1", r.game.monarch == some 1)] ]

private def effects : List Test :=
  let attic : Card := { front := { name := "Attic", manaCost := some [.generic 1], line := { types := [.enchantment], subtypes := [.enchantment .room] }, abilities := [act [] (gain 1)] }
                        back := some { name := "Cellar", manaCost := some [.generic 5], line := { types := [.enchantment], subtypes := [.enchantment .room] }, abilities := [act [] (gain 10)] }, layout := .room }
  let omen : Card := { front := { name := "Dragon", manaCost := some [.generic 5], power := some 5, toughness := some 5, line := { types := [.creature] } }
                       back := some { name := "Spark", manaCost := some [.generic 1], line := { types := [.sorcery], subtypes := [] }, abilities := [burn 2] }, layout := .omen }
  let sleeper : Card := MTG.Cards.creature "Sleeper" [.generic 1] { types := [.creature] } 5 5 [.morph [.generic 1]]
  let madcap : Card := cr "Corpse" 1 3 3 [.keyword { kind := .madness, cost := g 5 }]
  let bond : Card := cr "Warden" 1 1 1 [act [] (.modify T [.modPT 3 3] .whileSourceRemains) anyBear]
  [ k "setting a life total" [{ field := [lever (.setLife .each 10)] , life := 3 }, {}] [[.use "Lever"]] fun r => [("both 10", r.life 0 == 10 && r.life 1 == 10)],
    k "unlocking a door" [{ field := lever (.unlockDoor (field (.subtype (.enchantment .room)))) :: wastes 1, hand := [attic] }, {}] [[.cast "Attic", .resolve, .use "Lever", .resolve, .use "Attic // Cellar" 1]] fun r => [("the other half works", r.life 0 == 30)],
    k "removing a creature from combat" [{ field := [bear, cr "Ox" 1 3 3] }, { field := [lever (.removeFromCombat T) anyBear] }] [[.attack ["Bear", "Ox"], .wait .main2], [.wait .declareAttackers, .use "Lever", .pick ["Ox"]]] fun r => [("only the Bear hit", r.life 1 == 18 && r.tapped "Ox")],
    k "turning a permanent face down and up" [{ field := [sleeper, lever (.turnFaceDown T) anyBear "Hide"] ++ wastes 1 }, {}] [[.use "Hide", .pick ["Sleeper"]]] fun r => [("a 2/2 without a name", r.pt "" == some (2, 2) && r.count .battlefield "Sleeper" == 0)],
    k "… and up again" [{ field := [sleeper, lever (.turnFaceDown T) anyBear "Hide", lever (.turnFaceUp T) anyBear "Show"] }, {}] [[.use "Hide", .pick ["Sleeper"], .resolve, .use "Show"]] fun r => [("5/5", r.pt "Sleeper" == some (5, 5))],
    k "healing" [{ field := [cr "Ox" 1 4 4, lever (.heal (field creature))] ++ wastes 2, hand := [bolt, bolt] }, {}] [[.cast "Bolt", .pick ["Ox"], .resolve, .use "Lever", .resolve, .cast "Bolt", .pick ["Ox"]]] fun r => [("survived", r.count .battlefield "Ox" == 1)],
    k "casting a copy of a card" [{ field := [lever (.castCopy (.target 0)) [tgtIn .graveyard instantOrSorcery]], graveyard := [sorcery "Hope" 5 [spell (gain 5)]] }, {}] [[.use "Lever", .pick ["Hope"], .yes]] fun r => [("5 life", r.life 0 == 25), ("the card stays", r.count .graveyard "Hope" == 1)],
    k "an omen goes back to the library" [{ field := wastes 1, hand := [omen] }, {}] [[.cast "Dragon" 1]] fun r => [("2 damage", r.life 1 == 18), ("shuffled in", r.count .library "Dragon" == 1)],
    k "until end of combat" [{ field := [bear, lever (.modify T [.modPT 3 0] .endOfCombat) anyBear] }, {}] [[.use "Lever", .pick ["Bear"], .attack ["Bear"], .wait .main2]] fun r => [("5 damage", r.life 1 == 15), ("over", r.pt "Bear" == some (2, 2))],
    k "for as long as the source remains" [{ field := bond :: bear :: wastes 1, hand := [kill] }, {}] [[.use "Warden", .pick ["Bear"], .resolve, .cast "Kill", .pick ["Warden"]]] fun r => [("over", r.pt "Bear" == some (2, 2))],
    k "… and not before" [{ field := bond :: bear :: wastes 1, hand := [kill] }, {}] [[.use "Warden", .pick ["Bear"], .wait .upkeep]] fun r => [("5/5", r.pt "Bear" == some (5, 5))],
    k "discarding at random" [{ field := [lever (.discard .opponents 1 .any .random)] }, { hand := [bear, bolt] }] [[.use "Lever"]] fun r => [("one card", r.handSize 1 == 1)],
    k "madness given up" [{ field := lever (.discard .you 1) :: wastes 1, hand := [madcap] }, {}] [[.use "Lever", .resolve, .no]] (unfinished := true) fun r => [("in the graveyard", r.count .graveyard "Corpse" == 1)],
    k "designating a player" [{ field := [lever (.playerDesignate .you "blessed"), ench "Halo" [teamGets creature 1 1 [] (.playerHas .you "blessed")], bear] }, {}] [[.use "Lever"]] fun r => [("3/3", r.pt "Bear" == some (3, 3))] ]

private def layers : List Test :=
  let king : Card := MTG.Cards.creature "King" [.generic 1] { types := [.creature], supertypes := [.legendary] } 2 2
  [ k "removing a supertype" [{ field := [king, ench "Mirror" [static (.modify creature [.removeSupertypes [.legendary]])]] ++ wastes 1, hand := [king] }, {}] [[.cast "King"]] fun r => [("both stay", r.count .battlefield "King" == 2)],
    k "all lands are Islands" [{ field := [land "Cave" { types := [.land] } [act [] (gain 1)], ench "Flood" [static (.modify .land [.setLandType .island])]], hand := [card "Sap" [.colored .blue] { types := [.sorcery] } [spell (gain 5)]] }, {}]
      [[.cast "Sap"]] fun r => [("blue mana", r.life 0 == 25), ("its own ability is gone", ((r.named .battlefield "Cave").flatMap fun o => (r.game.env.chars o).abilities).isEmpty)],
    k "a color in addition" [{ field := [bear, ench "Ink" [static (.modify creature [.addColors [.blue]])]] }, {}] [] fun r => [("green and blue", matching r (.color .green &&& .color .blue) == ["Bear"])],
    k "switching power and toughness" [{ field := [cr "Ox" 1 1 4, lever (.modify T [.switchPT] .endOfTurn) anyBear "Twist", lever (pump T 2 0) anyBear "Push"] }, {}] [[.use "Twist", .pick ["Ox"], .resolve, .use "Push", .pick ["Ox"]]] fun r => [("4/3: the switch comes last", r.pt "Ox" == some (4, 3))] ]

private def decks : List Test :=
  let buddy : Card := cr "Buddy" 1 3 3 [static (.companion (.sameType nonland))]
  let build (more : List Card) : Game := Game.start [(List.replicate 40 bear ++ more ++ List.replicate 15 forest, []), (List.replicate 60 forest, [])] {} [[buddy]]
  [ { name := "a companion for a deck of creatures", start := fun _ => build (List.replicate 5 (cr "Golem" 1 1 1)), script := [[.pick ["Buddy"], .wait .upkeep], []], checks := fun r => [("revealed", (r.game.player 0).companion.isSome)] },
    { name := "… with an instant in it", start := fun _ => build (List.replicate 5 bolt), script := [[.pick ["Buddy"], .wait .upkeep], []], checks := fun r => [("not revealed", (r.game.player 0).companion.isNone)], unfinished := true } ]

def remainingTests : List Test :=
  countersAndStats ++ amounts ++ conditions ++ costs ++ triggers ++ limits ++ effects ++ layers ++ decks

end MTG.Test
