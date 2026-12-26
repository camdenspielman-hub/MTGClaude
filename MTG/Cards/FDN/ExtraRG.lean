import MTG.Cards.FDN.Red

/-! # Foundations: red and green cards from #533 on -/

namespace MTG.Cards.FDN

def beast33 := tok "Beast" [.green] [.beast] 3 3
def beast44 := tok "Beast" [.green] [.beast] 4 4

defcard 533 "Battle-Rattle Shaman" "{3}{R}" "Creature — Goblin Shaman" 2/2 [
  atYour .beginCombat (.may (pump T 2 0)) [tgt .creature]]
defcard 534 "Carnelian Orb of Dragonkind" "{2}{R}" "Artifact" [
  act [.tap] (.addMana (.exactly [.color .red]) { givesHaste := some (.creature &&& .tribe .dragon) })]
defcard 535 "Dragon Fodder" "{1}{R}" "Sorcery" [spell (make 2 goblin11)]
defcard 536 "Dragonlord's Servant" "{1}{R}" "Creature — Goblin Shaman" 1/3 [
  static (.spellCost .you (.tribe .dragon) (.less 1))]
defcard 537 "Dropkick Bomber" "{2}{R}" "Creature — Goblin Warrior" 2/3 [
  teamGets (.tribe .goblin &&& .yours &&& .other) 1 1,
  act [.mana (mana! "{R}")] (gain T [.has .flying,
      .addAbility (whenever (.dealsDamage .self (some .any) (some .each) (some true))
        (.sacrificeThose me))])
    [tgt (.tribe .goblin &&& .yours &&& .other)]]
defcard 538 "Fire Elemental" "{3}{R}{R}" "Creature — Elemental" 5/4
defcard 539 "Goblin Oriflamme" "{1}{R}" "Enchantment" [teamGets (.mine &&& .attacking) 1 0]
defcard 540 "Goblin Smuggler" "{2}{R}" "Creature — Goblin Rogue" 2/2 [.haste,
  act [.tap] (gain T [.quality .cantBeBlocked]) [tgt (.creature &&& .other &&& .powerLE 2)]]
defcard 541 "Kargan Dragonrider" "{1}{R}" "Creature — Human Warrior" 2/2 [
  selfHas [.has .flying] (youControl (.tribe .dragon))]
defcard 542 "Kindled Fury" "{R}" "Instant" [spell (pump T 1 0 [.has .firstStrike]) [tgt .creature]]
defcard 543 "Raging Redcap" "{2}{R}" "Creature — Goblin Knight" 1/2 [.doubleStrike]
defcard 544 "Rapacious Dragon" "{4}{R}" "Creature — Dragon" 3/3 [.flying, etb (make 2 treasure)]
defcard 545 "Scorching Dragonfire" "{1}{R}" "Instant" [
  spell (damageTo T 3 >>
      .shield T (.goesElsewhere .self (some .battlefield) .graveyard .exile .top) .endOfTurn)
    [tgt (.creature ||| .planeswalker)]]
defcard 546 "Seize the Spoils" "{2}{R}" "Sorcery" [
  staticIn [.stack] (.additionalCost [.discard 1 .any]), spell (.draw .you 2 >> make 1 treasure)]
defcard 547 "Skyraker Giant" "{2}{R}{R}" "Creature — Giant" 4/3 [.reach]
defcard 548 "Swab Goblin" "{1}{R}" "Creature — Goblin Pirate" 2/2
defcard 549 "Terror of Mount Velus" "{5}{R}{R}" "Creature — Dragon" 5/5 [.flying, .doubleStrike,
  etb (gain (field .mine) [.has .doubleStrike])]
defcard 550 "Volley Veteran" "{3}{R}" "Creature — Goblin Warrior" 4/2 [
  etb (damageTo T (countField (.tribe .goblin &&& .yours))) [tgt .enemy]]
defcard 551 "Aggressive Mammoth" "{3}{G}{G}{G}" "Creature — Elephant" 8/8 [.trample,
  teamHas (.mine &&& .other) [.has .trample]]
defcard 552 "Bear Cub" "{1}{G}" "Creature — Bear" 2/2
defcard 553 "Biogenic Upgrade" "{4}{G}{G}" "Sorcery" [
  spell (.distributeCounters 0 .p1p1 >> .doubleCounters T (some .p1p1))
    [{ tgt .creature 1 3 with divide := some 3 }]]
defcard 554 "Druid of the Cowl" "{1}{G}" "Creature — Elf Druid" 1/3 [tapFor [.color .green]]
defcard 555 "Joraga Invocation" "{4}{G}{G}" "Sorcery" [
  spell (pump (field .mine) 3 3 [.quality .mustBeBlocked])]
defcard 556 "Magnigoth Sentry" "{3}{G}" "Creature — Treefolk" 4/4 [.reach]
defcard 557 "New Horizons" "{2}{G}" "Enchantment — Aura" [.enchant .land, etb (grow T) [tgt .mine],
  attachedHas [.addAbility (act [.tap] (.addMana (.anyOneColor 2)))]]
defcard 558 "Tajuru Pathwarden" "{4}{G}" "Creature — Elf Warrior Ally" 5/4 [.vigilance, .trample]
defcard 559 "Thornweald Archer" "{1}{G}" "Creature — Elf Archer" 2/1 [.reach, .deathtouch]
defcard 560 "Thrashing Brontodon" "{1}{G}{G}" "Creature — Dinosaur" 3/4 [
  act [.mana (mana! "{1}"), .sacrificeSelf] (.destroy T) [tgt (.artifact ||| .enchantment)]]
defcard 561 "Wildheart Invoker" "{2}{G}{G}" "Creature — Elf Shaman" 4/3 [
  act [.mana (mana! "{8}")] (pump T 5 5 [.has .trample]) [tgt .creature]]
defcard 618 "Ball Lightning" "{R}{R}{R}" "Creature — Elemental" 6/1 [.trample, .haste,
  whenever (.begins .endStep .each) (.sacrificeThose me)]
defcard 619 "Bolt Bend" "{3}{R}" "Instant" [costsLess 3 (youControl bigCreature),
  spell (.changeTarget (.target 0)) [tgtIn .stack ((.spell ||| .ability) &&& .withTargets 1)]]
defcard 620 "Crash Through" "{R}" "Sorcery" [spell (gain (field .mine) [.has .trample] >> .draw .you 1)]
defcard 621 "Dragon Mage" "{5}{R}{R}" "Creature — Dragon Wizard" 5/5 [.flying,
  hitsPlayer (.discardHand .each >> .draw .each 7)]
defcard 622 "Dragonmaster Outcast" "{R}" "Creature — Human Shaman" 1/1 [
  atYour .upkeep (make 1 dragon55) (cond := youControl .land 6)]
defcard 623 "Ghitu Lavarunner" "{R}" "Creature — Human Wizard" 1/2 [
  selfGets 1 0 [.has .haste] (.cmp (countYard .instantOrSorcery) .ge 2)]
defcard 624 "Giant Cindermaw" "{2}{R}" "Creature — Dinosaur Beast" 4/3 [.trample,
  static (.player .each .cantGainLife)]
defcard 625 "Harmless Offering" "{2}{R}" "Sorcery" [
  spell (.modify T2 [.control (.target 0)] .forever) [tgtOpponent, tgt .yours]]
defcard 626 "Hoarding Dragon" "{3}{R}{R}" "Creature — Dragon" 4/4 [.flying,
  etb (.may (.search .you .artifact 1 .exile)), dies (.may (.toHand (.ref .linked)))]
defcard 627 "Lathliss, Dragon Queen" "{4}{R}{R}" "Legendary Creature — Dragon" 6/6 [.flying,
  whenever (.enters (.tribe .dragon &&& .yours &&& .other &&& .nontoken)) (make 1 dragon55),
  act [.mana (mana! "{1}{R}")] (pump (field (.tribe .dragon &&& .yours)) 1 0)]
defcard 628 "Mindsparker" "{1}{R}{R}" "Creature — Elemental" 3/2 [.firstStrike,
  whenever (.casts .opponents (.instantOrSorcery &&& (.color .white ||| .color .blue)))
    (damageEach .event 2)]
defcard 629 "Obliterating Bolt" "{1}{R}" "Sorcery" [
  spell (damageTo T 4 >>
      .shield T (.goesElsewhere .self (some .battlefield) .graveyard .exile .top) .endOfTurn)
    [tgt (.creature ||| .planeswalker)]]
defcard 630 "Ravenous Giant" "{2}{R}{R}" "Creature — Giant" 5/5 [atYour .upkeep (damageEach .you 1)]
defcard 631 "Redcap Gutter-Dweller" "{2}{R}{R}" "Creature — Goblin Warrior" 3/3 [.menace,
  etb (make 2 (tok "Rat" [.black] [.rat] 1 1 [] [selfHas [.quality .cantBlock]])),
  atYour .upkeep (.may (.sacrifice .you 1 (.creature &&& .other)) (grow me >> impulse 1 .endOfTurn))]
defcard 632 "Stromkirk Noble" "{R}" "Creature — Vampire Noble" 1/1 [
  selfHas [.quality (.cantBeBlockedBy (.tribe .human))], hitsPlayer (grow me)]
defcard 633 "Taurean Mauler" "{2}{R}" "Creature — Shapeshifter" 2/2 [.kw .changeling,
  whenever (.casts .opponents .any) (.may (grow me))]
defcard 634 "Viashino Pyromancer" "{1}{R}" "Creature — Lizard Wizard" 2/1 [
  etb (damageAny 2) [{ filter := some .planeswalker, players := some .each }]]
defcard 635 "Circuitous Route" "{3}{G}" "Sorcery" [
  spell (.search .you (.basicLand ||| .subtype (.land .gate)) 2 .battlefield (tapped := true))]
defcard 636 "Fierce Empath" "{2}{G}" "Creature — Elf" 1/1 [
  etb (.may (.search .you (.creature &&& .stat .manaValue .ge 6) 1 .hand))]
defcard 637 "Fynn, the Fangbearer" "{1}{G}" "Legendary Creature — Human Warrior" 1/3 [.deathtouch,
  whenever (.dealsDamage (.mine &&& .keyword .deathtouch) none (some .each) (some true))
    (.playerCounters .event .poison 2)]
defcard 638 "Gnarlback Rhino" "{2}{G}{G}" "Creature — Rhino" 4/4 [.trample,
  whenever (.casts .you (.targeting .self)) (.draw .you 1)]
defcard 639 "Heroes' Bane" "{3}{G}{G}" "Creature — Hydra" 0/0 [entersWith 4,
  act [.mana (mana! "{2}{G}{G}")] (grow me (.stat .power .self))]
defcard 640 "Mold Adder" "{G}" "Creature — Fungus Snake" 1/1 [
  whenever (.casts .opponents (.color .blue ||| .color .black)) (.may (grow me))]
defcard 641 "Ordeal of Nylea" "{1}{G}" "Enchantment — Aura" [.enchant .creature,
  whenever (.attacks (.is .attached)) (grow (.ref .attached) >>
    .whenC (.cmp (.counters .p1p1 .attached) .ge 3) (.sacrificeThose me)),
  whenever (.sacrifices .you .self) (.search .you .basicLand 2 .battlefield (tapped := true))]
defcard 642 "Predator Ooze" "{G}{G}{G}" "Creature — Ooze" 1/1 [.indestructible, attacks (grow me),
  whenever (.dies (.creature &&& .damagedThisTurnBy .self)) (grow me)]
defcard 643 "Primal Might" "{X}{G}" "Sorcery" [
  spell (pump T .x .x >> .fight (.target 0) (.target 1)) [tgt .mine, upTo 1 (.creature &&& ~~~.yours)]]
defcard 644 "Primeval Bounty" "{5}{G}" "Enchantment" [
  whenever (.casts .you .creature) (make 1 beast33),
  whenever (.casts .you .noncreature) (grow T 3) [tgt .mine], landfall (.gainLife .you 3)]
defcard 645 "Rampaging Baloths" "{4}{G}{G}" "Creature — Beast" 6/6 [.trample, landfall (make 1 beast44)]
defcard 646 "Springbloom Druid" "{2}{G}" "Creature — Elf Druid" 1/1 [
  etb (.may (.sacrifice .you 1 .land) (.search .you .basicLand 2 .battlefield (tapped := true)))]
defcard 647 "Surrak, the Hunt Caller" "{2}{G}{G}" "Legendary Creature — Human Warrior" 5/4 [
  atYour .beginCombat (gain T [.has .haste]) [tgt .mine] (.cmp (.total .power (field .mine)) .ge 8)]
defcard 648 "Venom Connoisseur" "{1}{G}" "Creature — Human Druid" 2/2 [
  whenever (.enters (.mine &&& .other)) (gain me [.has .deathtouch] >>
    .whenC (.cmp .timesResolved .eq 2) (gain (field .mine) [.has .deathtouch]))]
defcard 649 "Vizier of the Menagerie" "{3}{G}" "Creature — Snake Cleric" 3/4 [
  static (.player .you .lookAtTop),
  static (.permission { zone := .library, topOnly := true, filter := .creature &&& .owned }),
  static (.player .you (.anyManaFor .creature))]
defcard 650 "Wildborn Preserver" "{1}{G}" "Creature — Elf Archer" 2/2 [.flash, .reach,
  whenever (.enters (.mine &&& .other &&& ~~~(.tribe .human)))
    (.mayPay .you [.mana (mana! "{X}")] (.whenYouDo (Body.of (grow me .x))) .skip)]
defcard 715 "Gratuitous Violence" "{2}{R}{R}{R}" "Enchantment" [
  static (.replacement (.damage .mine (some .any) (some .each) none (.change (.times 2))))]
defcard 716 "Guttersnipe" "{2}{R}" "Creature — Goblin Shaman" 2/2 [
  whenever (.casts .you .instantOrSorcery) (damageEach .opponents 2)]
defcard 717 "Impact Tremors" "{1}{R}" "Enchantment" [whenever (.enters .mine) (damageEach .opponents 1)]
defcard 718 "Gigantosaurus" "{G}{G}{G}{G}{G}" "Creature — Dinosaur" 10/10
defcard 719 "Imperious Perfect" "{2}{G}" "Creature — Elf Warrior" 2/2 [
  teamGets (.tribe .elf &&& .yours &&& .other) 1 1,
  act [.mana (mana! "{G}"), .tap] (make 1 (tok "Elf Warrior" [.green] [.elf, .warrior] 1 1))]
defcard 720 "Pelakka Wurm" "{4}{G}{G}{G}" "Creature — Wurm" 7/7 [.trample, etb (.gainLife .you 7),
  dies (.draw .you 1)]

end MTG.Cards.FDN
