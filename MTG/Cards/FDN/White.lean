import MTG.Cards.FDN.Tokens

/-! # Foundations: white (main set) -/

namespace MTG.Cards.FDN

defcard 2 "Arahbo, the First Fang" "{2}{W}" "Legendary Creature — Cat Avatar" 2/2 [
  teamGets (.tribe .cat &&& .yours &&& .other) 1 1,
  whenever (.enters (.self ||| .nontoken &&& .tribe .cat &&& .yours)) (make 1 cat11)]
defcard 3 "Armasaur Guide" "{4}{W}" "Creature — Dinosaur" 4/4 [.vigilance,
  whenever (.playerAttacks .you .any 3) (grow T) [tgt .mine]]
defcard 4 "Cat Collector" "{2}{W}" "Creature — Human Citizen" 3/2 [
  etb (make 1 food),
  whenever (.gainsLife .you) (make 1 cat11) (given := .yourTurn &&& firstGain)]
defcard 5 "Celestial Armor" "{2}{W}" "Artifact — Equipment" [.flash,
  etb (.attach .self (.target 0) >> gain T [.has .hexproof, .has .indestructible]) [tgt .mine],
  attachedGets 2 0 [.has .flying],
  .equip (mana! "{3}{W}")]
defcard 6 "Claws Out" "{3}{W}{W}" "Instant" [.affinity (.tribe .cat),
  spell (pump (field .mine) 2 2)]
defcard 7 "Crystal Barricade" "{1}{W}" "Artifact Creature — Wall" 0/4 [.defender,
  static (.player .you .hexproof),
  static (.replacement (.damage .any (some (.mine &&& .other)) none (some false) .prevent))]
defcard 8 "Dauntless Veteran" "{1}{W}{W}" "Creature — Human Soldier" 2/2 [
  attacks (pump (field .mine) 1 1)]
defcard 9 "Dazzling Angel" "{2}{W}" "Creature — Angel" 2/3 [.flying,
  whenever (.enters (.mine &&& .other)) (.gainLife .you 1)]
defcard 10 "Divine Resilience" "{W}" "Instant" [.kicker (mana! "{2}{W}"),
  spell (gain T [.has .indestructible]) [tgt .mine (.ite .kicked 0 1) (.ite .kicked anyNumber 1)]]
defcard 11 "Exemplar of Light" "{2}{W}{W}" "Creature — Angel" 3/3 [.flying,
  whenever (.gainsLife .you) (grow me),
  whenever (.countersPut .you (some .p1p1) .self) (.draw .you 1) (perTurn := some 1)]
defcard 12 "Felidar Savior" "{3}{W}" "Creature — Cat Beast" 2/3 [.lifelink,
  etb (grow T) [upTo 2 (.mine &&& .other)]]
defcard 13 "Fleeting Flight" "{W}" "Instant" [
  spell (grow T >> gain T [.has .flying] >>
    .shield T (.damage .any (some .self) none (some true) .prevent) .endOfTurn) [tgt .creature]]
defcard 14 "Guarded Heir" "{5}{W}" "Creature — Human Noble" 1/1 [.lifelink, etb (make 2 knight33)]
defcard 15 "Hare Apparent" "{1}{W}" "Creature — Rabbit Noble" 2/2 [
  etb (make (countField (.mine &&& .other &&& .named "Hare Apparent")) rabbit11),
  static .anyNumberInDeck]
defcard 16 "Helpful Hunter" "{1}{W}" "Creature — Cat" 1/1 [etb (.draw .you 1)]
defcard 17 "Herald of Eternal Dawn" "{4}{W}{W}{W}" "Creature — Angel" 6/6 [.flash, .flying,
  static (.player .you .cantLose), static (.player .opponents .cantWin)]
defcard 18 "Inspiring Paladin" "{2}{W}" "Creature — Human Knight" 3/3 [
  selfHas [.has .firstStrike] .yourTurn,
  teamHas (.mine &&& .withP1P1) [.has .firstStrike] .yourTurn]
defcard 19 "Joust Through" "{W}" "Instant" [
  spell (damageTo T 3 >> .gainLife .you 1) [tgt (.creature &&& (.attacking ||| .blocking))]]
defcard 20 "Luminous Rebuke" "{4}{W}" "Instant" [
  costsLess 3 (.isA .self (.targeting (.creature &&& .tapped))),
  spell (.destroy T) [tgt .creature]]
defcard 21 "Prideful Parent" "{2}{W}" "Creature — Cat" 2/2 [.vigilance, etb (make 1 cat11)]
defcard 22 "Raise the Past" "{2}{W}{W}" "Sorcery" [
  spell (.toBattlefield (.all .graveyard (.creature &&& .owned &&& .mvLE 2)))]
defcard 23 "Skyknight Squire" "{1}{W}" "Creature — Cat Scout" 1/1 [
  whenever (.enters (.mine &&& .other)) (grow me),
  selfHas [.has .flying, .addSubtypes [.creature .knight]] (.cmp (.counters .p1p1 .self) .ge 3)]
defcard 24 "Squad Rallier" "{3}{W}" "Creature — Human Scout" 3/4 [
  act [.mana (mana! "{2}{W}")] (.dig 4 (.creature &&& .powerLE 2) 1)]
defcard 25 "Sun-Blessed Healer" "{1}{W}" "Creature — Human Cleric" 3/1 [.kicker (mana! "{1}{W}"),
  .lifelink,
  etb (.toBattlefield T) [tgtIn .graveyard (.nonland &&& .permanentCard &&& .owned &&& .mvLE 2)]
    .kicked]
defcard 26 "Twinblade Blessing" "{1}{W}{W}" "Enchantment — Aura" [.flash, .enchant .creature,
  attachedHas [.has .doubleStrike]]
defcard 27 "Valkyrie's Call" "{3}{W}{W}" "Enchantment" [
  whenever (.dies (.mine &&& .nontoken &&& ~~~(.tribe .angel)))
    (.toBattlefield (.ref .eventCard) (counters := [(.p1p1, 1)])
      (mods := [.has .flying, .addSubtypes [.creature .angel]]))]
defcard 28 "Vanguard Seraph" "{3}{W}" "Creature — Angel Warrior" 3/3 [.flying,
  whenever (.gainsLife .you) (.surveil 1) (given := firstGain)]
defcard 134 "Ajani, Caller of the Pride" "{1}{W}{W}" "Legendary Planeswalker — Ajani" loyalty 4 [
  loyalty 1 (grow T) [upTo 1 .creature],
  loyalty (-3) (gain T [.has .flying, .has .doubleStrike]) [tgt .creature],
  loyalty (-8) (make (.life .you) cat22)]
defcard 135 "Ajani's Pridemate" "{1}{W}" "Creature — Cat Soldier" 2/2 [
  whenever (.gainsLife .you) (grow me)]
defcard 136 "Angel of Finality" "{3}{W}" "Creature — Angel" 3/4 [.flying,
  etb (.exileGraveyard (.target 0)) [tgtPlayer]]
defcard 137 "Authority of the Consuls" "{W}" "Enchantment" [
  static (.replacement (.entersTapped .enemy)),
  whenever (.enters .enemy) (.gainLife .you 1)]
defcard 138 "Banishing Light" "{2}{W}" "Enchantment" [
  etb (.exileUntilLeaves T) [tgt (.nonland &&& .theirs)]]
defcard 139 "Cathar Commando" "{1}{W}" "Creature — Human Soldier" 3/1 [.flash,
  act [.mana (mana! "{1}"), .sacrificeSelf] (.destroy T) [tgt (.artifact ||| .enchantment)]]
defcard 140 "Day of Judgment" "{2}{W}{W}" "Sorcery" [spell (.destroy (field .creature))]
defcard 141 "Giada, Font of Hope" "{1}{W}" "Legendary Creature — Angel" 2/2 [.flying, .vigilance,
  static (.replacement (.entersWithCounters (.tribe .angel &&& .yours &&& .other) .p1p1
    (countField (.tribe .angel &&& .yours)))),
  act [.tap] (.addMana (.exactly [.color .white]) { onlyCast := some (.tribe .angel) })]
defcard 142 "Healer's Hawk" "{W}" "Creature — Bird" 1/1 [.flying, .lifelink]
defcard 143 "Make Your Move" "{2}{W}" "Instant" [
  spell (.destroy T) [tgt (.artifact ||| .enchantment ||| .creature &&& .powerGE 4)]]
defcard 144 "Mischievous Pup" "{2}{W}" "Creature — Dog" 3/1 [.flash,
  etb (.toHand T) [upTo 1 (.yours &&& .other)]]
defcard 145 "Resolute Reinforcements" "{1}{W}" "Creature — Human Soldier" 1/1 [.flash,
  etb (make 1 soldier11)]
defcard 146 "Savannah Lions" "{W}" "Creature — Cat" 2/1
defcard 147 "Serra Angel" "{3}{W}{W}" "Creature — Angel" 4/4 [.flying, .vigilance]
defcard 148 "Stroke of Midnight" "{2}{W}" "Instant" [
  spell (.destroy T >> .create (.controller (.target 0)) 1 human11) [tgt .nonland]]
defcard 149 "Youthful Valkyrie" "{1}{W}" "Creature — Angel" 1/3 [.flying,
  whenever (.enters (.tribe .angel &&& .yours &&& .other)) (grow me)]

end MTG.Cards.FDN
