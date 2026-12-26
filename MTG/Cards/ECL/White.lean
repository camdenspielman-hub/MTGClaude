import MTG.Cards.ECL.Tokens

/-! # Lorwyn Eclipsed: white cards, and the first colorless ones -/

namespace MTG.Cards.ECL

defcard 1 "Changeling Wayfinder" "{3}" "Creature — Shapeshifter" 1/2 [changeling,
  etb (.may (.search .you .basicLand 1 .hand))]
defcard 2 "Rooftop Percher" "{5}" "Creature — Shapeshifter" 3/3 [changeling, .flying,
  etb (.exile T >> .gainLife .you 3) [tgtIn .graveyard .any 0 2]]
defcard 3 "Adept Watershaper" "{2}{W}" "Creature — Merfolk Cleric" 3/4 [
  teamHas (.mine &&& .tapped &&& .other) [.has .indestructible]]
defcard 4 "Ajani, Outland Chaperone" "{1}{W}{W}" "Legendary Planeswalker — Ajani" loyalty 3 [
  loyalty 1 (make 1 kithkin11),
  loyalty (-2) (damageTo T 4) [tgt (.creature &&& .tapped)],
  loyalty (-8) (.lookAt (.top .you (.life .you)) >> .note 0 >>
    .chooseObjects .you .library (.is (.noted 0) &&& .nonland &&& .permanentCard &&& .mvLE 3) 0 anyNumber >>
    .toBattlefield it >> .shuffle .you)]
defcard 5 "Appeal to Eirdu" "{3}{W}" "Instant" [convoke, spell (pump T 2 1) [tgt .creature 1 2]]
defcard 6 "Bark of Doran" "{1}{W}" "Artifact — Equipment" [attachedGets 0 1,
  attachedHas [.quality (.assignsWith .toughness)]
    (.cmp (.stat .toughness .attached) .gt (.stat .power .attached)),
  .equip (mana! "{1}")]
defcard 7 "Brigid, Clachan's Heart" "{2}{W}" "Legendary Creature — Kithkin Warrior" 3/2 [
    arrives (make 1 kithkin11), turnsFor (mana! "{G}")]
  back "Brigid, Doun's Mind" "G" "Legendary Creature — Kithkin Soldier" 3/2 [
    act [.tap] (.addMana (.manyOf (countField (.mine &&& .other)) [.color .green, .color .white])),
    turnsFor (mana! "{W}")]
defcard 8 "Burdened Stoneback" "{1}{W}" "Creature — Giant Warrior" 4/4 [entersWith 2 .m1m1,
  actSorcery [.mana (mana! "{1}{W}"), removeCounter] (gain T [.has .indestructible]) [tgt .creature]]
defcard 9 "Champion of the Clachan" "{3}{W}" "Creature — Kithkin Knight" 4/5 (.flash :: champion .kithkin ++ [
  teamGets (.tribe .kithkin &&& .yours &&& .other) 1 1])
defcard 10 "Clachan Festival" "{2}{W}" "Kindred Enchantment — Kithkin" [
  etb (make 2 kithkin11), act [.mana (mana! "{4}{W}")] (make 1 kithkin11)]
defcard 11 "Crib Swap" "{2}{W}" "Kindred Instant — Shapeshifter" [changeling,
  spell (.exile T >> .as (.controller (.target 0)) (make 1 shapeshifter11)) [tgt .creature]]
defcard 12 "Curious Colossus" "{5}{W}{W}" "Creature — Giant Warrior" 7/7 [
  etb (.modify (field (.creature &&& .controlledBy .target))
    [.loseAllAbilities, .addSubtypes [.creature .coward], .setPT (some 1) (some 1)] .forever) [tgtOpponent]]
defcard 13 "Eirdu, Carrier of Dawn" "{3}{W}{W}" "Legendary Creature — Elemental God" 5/5 [
    .flying, .lifelink, static (.modifyIn .stack (.creature &&& .yours) [.has .convoke]),
    turnsFor (mana! "{B}")]
  back "Isilu, Carrier of Twilight" "B" "Legendary Creature — Elemental God" 5/5 [
    .flying, .lifelink, teamHas (.mine &&& .nontoken &&& .other) [.has .persist], turnsFor (mana! "{W}")]
defcard 14 "Encumbered Reejerey" "{1}{W}" "Creature — Merfolk Soldier" 5/4 [entersWith 3 .m1m1,
  whenever (.taps .self) (.removeCounters me .m1m1 1) (given := shrunken)]
defcard 15 "Evershrike's Gift" "{W}" "Enchantment — Aura" [.enchant .creature,
  attachedGets 1 0 [.has .flying],
  .activated { cost := [.mana (mana! "{1}{W}"), .blight 2], zone := .graveyard, sorcerySpeed := true
               body := Body.of (.toHand me) }]
defcard 16 "Flock Impostor" "{2}{W}" "Creature — Shapeshifter" 2/2 [changeling, .flash, .flying,
  etb (.toHand T) [upTo 1 (.mine &&& .other)]]
defcard 17 "Gallant Fowlknight" "{3}{W}" "Creature — Kithkin Knight" 3/4 [
  etb (pump (field .mine) 1 0 >> gain (field (.mine &&& .tribe .kithkin)) [.has .firstStrike])]
defcard 18 "Goldmeadow Nomad" "{W}" "Creature — Kithkin Scout" 1/2 [
  .activated { cost := [.mana (mana! "{W}"), .exileSelf], zone := .graveyard, sorcerySpeed := true
               body := Body.of (make 1 kithkin11) }]
defcard 19 "Keep Out" "{1}{W}" "Instant" [
  spellModes [mode (damageTo T 4) [tgt (.creature &&& .tapped)], mode (.destroy T) [tgt .enchantment]]]
defcard 20 "Kinbinding" "{3}{W}{W}" "Enchantment" [
  teamGets .mine (.creaturesEntered .you false) (.creaturesEntered .you false),
  atYour .beginCombat (make 1 kithkin11)]
defcard 21 "Kinsbaile Aspirant" "{W}" "Creature — Kithkin Citizen" 2/1 [
  alsoPay (.either (.behold (.tribe .kithkin)) (.mana (mana! "{2}"))),
  whenever (.enters (.mine &&& .other)) (pump me 1 1)]
defcard 22 "Kinscaer Sentry" "{1}{W}" "Creature — Kithkin Soldier" 2/2 [.firstStrike, .lifelink,
  attacks (.chooseObjects .you .hand (.creature &&& .owned &&& .mvLE (countField (.mine &&& .attacking))) 0 1 >>
    .putOnto it { tapped := true, attacking := true })]
defcard 23 "Kithkeeper" "{6}{W}" "Creature — Elemental" 3/3 [etb (make vivid kithkin11),
  act [.tapOthers 3 .creature] (pump me 3 0 [.has .flying])]
defcard 24 "Liminal Hold" "{3}{W}" "Enchantment" [
  etb (.exileUntilLeaves T >> .gainLife .you 2) [upTo 1 (.nonland &&& .theirs)]]
defcard 25 "Meanders Guide" "{2}{W}" "Creature — Merfolk Scout" 3/2 [
  attacks (.mayPay .you [.tapOthers 1 (.tribe .merfolk &&& .other)]
    (.whenYouDo (Body.of (.toBattlefield T) [fromYard (.creature &&& .mvLE 3)])) .skip)]
defcard 26 "Moonlit Lamenter" "{2}{W}" "Creature — Treefolk Cleric" 2/5 [entersWith 1 .m1m1,
  actSorcery [.mana (mana! "{1}{W}"), removeCounter] (.draw .you 1)]
defcard 27 "Morningtide's Light" "{3}{W}" "Sorcery" [
  spell (.exile T >> .note 0 >> .delayed (.begins .endStep .each)
      (Body.of (.toBattlefield (.ref (.noted 0)) (tapped := true))) >>
    .replace (.damage .any none (some .you) none .prevent) .untilYourNextTurn >> .exile me)
    [tgt .creature 0 anyNumber]]
defcard 28 "Personify" "{1}{W}" "Instant" [
  spell (.exile T >> .toBattlefield it >> make 1 shapeshifter11) [tgt .mine]]
defcard 29 "Protective Response" "{2}{W}" "Instant" [convoke,
  spell (.destroy T) [tgt (.creature &&& (.attacking ||| .blocking))]]
defcard 30 "Pyrrhic Strike" "{2}{W}" "Instant" [mayBlight 2,
  spellModes [mode (.destroy T) [tgt (.artifact ||| .enchantment)],
    mode (.destroy T) [tgt (.creature &&& .stat .manaValue .ge 3)]]
    (.ite (.paid "blight") 2 1) (.ite (.paid "blight") 2 1)]
defcard 31 "Reluctant Dounguard" "{2}{W}" "Creature — Kithkin Soldier" 4/4 [entersWith 2 .m1m1,
  whenever (.enters (.mine &&& .other)) (.removeCounters me .m1m1 1) (given := shrunken)]
defcard 32 "Rhys, the Evermore" "{1}{W}" "Legendary Creature — Elf Warrior" 2/2 [.flash,
  etb (gain T [.has .persist]) [tgt (.mine &&& .other)],
  actSorcery [.mana (mana! "{W}"), .tap] (.takeCounters T (any := true)) [tgt .mine]]
defcard 33 "Riverguard's Reflexes" "{1}{W}" "Instant" [
  spell (pump T 2 2 [.has .firstStrike] >> .untap T) [tgt .creature]]
defcard 34 "Shore Lurker" "{3}{W}" "Creature — Merfolk Scout" 3/3 [.flying, etb (surveil 1)]
defcard 35 "Slumbering Walker" "{3}{W}{W}" "Creature — Giant Warrior" 4/7 [entersWith 2 .m1m1,
  atYour .endStep (.mayPay .you [removeCounter]
    (.whenYouDo (Body.of (.toBattlefield T) [fromYard (.creature &&& .powerLE 2)])) .skip)]
defcard 36 "Spiral into Solitude" "{1}{W}" "Enchantment — Aura" [.enchant .creature,
  attachedHas [.quality .cantAttack, .quality .cantBlock],
  act [.mana (mana! "{1}{W}"), .blight 1, .sacrificeSelf] (.exile (.ref .attached))]
defcard 37 "Sun-Dappled Celebrant" "{4}{W}{W}" "Creature — Treefolk Cleric" 5/6 [convoke, .vigilance]
defcard 38 "Thoughtweft Imbuer" "{3}{W}" "Creature — Kithkin Advisor" 0/5 [
  whenever (.attacksAlone .mine) (pump (.ref .event)
    (countField (.tribe .kithkin &&& .yours)) (countField (.tribe .kithkin &&& .yours)))]
defcard 39 "Timid Shieldbearer" "{1}{W}" "Creature — Kithkin Soldier" 2/2 [
  act [.mana (mana! "{4}{W}")] (pump (field .mine) 1 1)]
defcard 40 "Tributary Vaulter" "{2}{W}" "Creature — Merfolk Warrior" 1/3 [.flying,
  whenever (.taps .self) (pump T 2 0) [tgt (.tribe .merfolk &&& .yours &&& .other)]]
defcard 41 "Wanderbrine Preacher" "{1}{W}" "Creature — Merfolk Cleric" 2/2 [
  whenever (.taps .self) (.gainLife .you 2)]
defcard 42 "Wanderbrine Trapper" "{W}" "Creature — Merfolk Scout" 2/1 [
  act [.mana (mana! "{1}"), .tap, .tapOthers 1 (.creature &&& .other)] (.tap T) [tgt .enemy]]
-- first a creature for each player, then what each of them has to sacrifice, all at the same time
defcard 43 "Winnowing" "{4}{W}{W}" "Sorcery" [convoke,
  spell (.eachPlayer .each (.chooseObjects .you .battlefield (.creature &&& .controlledBy .current) 1 1) >>
    .note 0 >>
    .eachPlayer .each (.consider (.only (.ref (.noted 0)) (.controlledBy .current)) >> .note 1 >>
      .consider (field (.creature &&& .controlledBy .current &&& ~~~.is (.noted 1) &&&
        ~~~.sharesTypeWith (.noted 1)))) >>
    .sacrificeThose it)]

end MTG.Cards.ECL
