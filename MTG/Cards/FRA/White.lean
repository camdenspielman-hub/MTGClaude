import MTG.Cards.Registry
import MTG.Cards.FRA.Tokens

/-! # Reality Fracture: white cards -/

namespace MTG.Cards.FRA
open Filter Ability

defcard 2 "Academic Ascent" "{1}{W}" "Instant" [
  spell (pump T 2 2 [.has .flying] >> Act.empowerJace 2) [tgt .creature]]
defcard 3 "Blossom-Blessed Angel" "{3}{W}" "Creature — Angel Cleric" 2/4 [.flying, .vigilance, prepared]
  prepare "Seed Suture" "{G/W}" "Sorcery" seedSuture
defcard 4 "Campus Crier" "{1}{W}" "Creature — Human Advisor" 3/1 [fromGrave (mana! "{1}") (Act.empowerJace 2)]
defcard 5 "Enlightened Confidant" "{1}{W}" "Creature — Kor Cleric" 2/1 [.lifelink,
  atYour .endStep (surveilPick (.mvLE (.thisTurn .lifeGained .you))) (cond := .cmp (.thisTurn .lifeGained .you) .ge 1)]
defcard 6 "Fateshaper Aspirant" "{4}{W}" "Creature — Rhino Cleric" 3/4 [
  wheneverModes (.enters .self) [mode (.toHand T) [fromYard .legendary],
    mode (grow T >> gain T [.has .vigilance, .has .indestructible]) [tgt .creature]]]
defcard 7 "Flickering Hound" "{3}{W}" "Creature — Dog" 2/2 [
  whenever (.casts .you .creature) (.exile T >> .toBattlefield it) [upTo 1 (.mine &&& .other)]]
defcard 8 "Generous Revival" "{2}{W}" "Sorcery" [
  spell (.toBattlefield T (counters := [(.p1p1, 1)])) [fromYard (.creature &&& .mvLE 3)],
  .flashback [.mana (mana! "{4}{W}")]]
defcard 9 "Germinate Recruits" "{2}{W}" "Instant" [spell (make (.thisTurn .lifeGained .you) cadet)]
defcard 10 "Graft Surgeon" "{2}{W}" "Creature — Human Cleric" 2/2 [entersWith 1, dies (.putSameCounters T .event) [upTo 1 .mine]]
defcard 11 "Guiding Hydra" "{X}{W}" "Creature — Hydra Horror" 1/0 [entersWith .x,
  atYour .beginCombat (.mayPay .you [.removeCounters .p1p1 1] (grow (field (.mine &&& .other))) .skip)]
defcard 12 "Hexhaven Battalion" "{4}{W}{W}" "Sorcery" [spell (make 3 cadet >> Act.empowerJace 2), basicLandcycling2]
defcard 13 "Kindred Judgment" "{5}{W}{W}" "Sorcery" [
  spell (.chooseValue .creatureType >> .destroy (field (.creature &&& ~~~.chosenType)))]
defcard 14 "Loyal Tutor" "{W}" "Instant" [spell (.searchToTop .planeswalker)]
defcard 15 "Memory Trap" "{2}{W}" "Enchantment" [etb (.exileUntilLeaves T) [tgt (.nonland &&& .theirs)]]
defcard 16 "Predictive Preparations" "{1}{W}" "Sorcery" [
  spell (grow T) [tgt .creature 1 2], .flashback [.mana (mana! "{3}{W}")]]
defcard 17 "Prophesied End" "{1}{W}" "Instant" [
  spell (.ite (.isA (.target 0) .attacking) (.destroy T) (.destroy T >> .draw (.controller (.target 0)) 1))
    [tgt .creature]]
defcard 18 "Refute Destiny" "{1}{W}" "Sorcery" [
  spell (.exile T >> surveil 1) [tgt (cp &&& (.color .green ||| .color .blue))]]
defcard 19 "Repurposed Enforcer" "{1}{W}" "Creature — Human Soldier" 3/2 [attacks (Act.empowerJace (countField .mine))]
defcard 20 "Return to the Light Realms" "{7}{W}{W}" "Sorcery" [
  spell (.toBattlefield (.all .graveyard (.owned &&& .permanentCard &&& .nonland)))]
defcard 21 "Shatterwing Pegasus" "{2}{W}" "Creature — Pegasus" 2/3 [.flying,
  act [.mana (mana! "{4}{W}")] (pump (field .mine) 1 1)]
defcard 22 "Surgical Precision" "{1}{W}" "Sorcery" [
  spellModes [mode (.destroy T >> .gainLife .you 1) [tgt (.creature &&& .stat .toughness .ge 4)],
    mode (.draw .you 1 >> .gainLife .you 2)]]
defcard 23 "Unflinching Hortimancer" "{1}{W}" "Creature — Human Cleric" 2/1 [.ward [.mana (mana! "{1}")],
  whenever (.gainsLife .you) (grow me)]
defcard 24 "Your Fate Ends Here" "{2}{W}" "Instant" [
  spell (.destroy T >> surveil 1) [tgt (cp &&& .stat .manaValue .ge 3)]]
defcard 195 "Ajani Resolute" "{1}{W}" "Legendary Planeswalker — Ajani" loyalty 2 [
  whenever (.gainsLife .you) (.putCounters me .loyalty 1), loyalty 0 (.gainLife .you 1), loyalty (-4) (make 1 pridemate),
  loyalty (-10) (.emblem .you [teamGets .mine 2 2])]
defcard 196 "Danitha, Sword of Hope" "{2}{W}" "Legendary Creature — Human Knight" 2/2 [.firstStrike,
  whenever (.casts .you (.subtype (.artifact .equipment) ||| .targeting (.mine &&& .inZone .battlefield))) (.draw .you 1)
    (perTurn := some 1)]
defcard 197 "Ghalta the Immovable" "{8}{W}" "Legendary Creature — Elder Dinosaur" 0/7 [
  costsLess (.greatest .toughness (field .mine)), teamHas .mine [.quality .attacksDespiteDefender],
  teamHas (.mine &&& .stat .toughnessMinusPower .ge 1) [.quality (.assignsWith .toughness)]]
defcard 198 "Gideon's Memorial" "{1}{W}" "Legendary Artifact" [teamGets (.mine &&& .token) 1 0 [.has .vigilance],
  act [.tap] (.addMana (.anyOneColor 1) { onlyCast := some .planeswalker }),
  fromHand (mana! "{1}{W}") (damageTo T 4) [tgt (.creature &&& (.attacking ||| .blocking))]]
defcard 199 "Koth of the Homestead" "{2}{W}" "Legendary Creature — Human Citizen" 2/3 [landfall (.gainLife .you 1),
  whenever (.enters (landType .plains &&& .yours)) (grow T) [tgt .creature]]
defcard 200 "Liliana the Faultless" "{W}" "Legendary Creature — Human Cleric" 1/1 [
  whenever (.enters (cp &&& .yours &&& .other)) (.gainLife .you 1),
  act [.mana (mana! "{1}"), .tap, .discard 1 .any] (gain T [.has .hexproof]) [tgt (cp &&& .yours &&& .other)]]
defcard 201 "Lyra, Archangel of Dawn" "{2}{W}" "Legendary Creature — Angel Knight" 3/3 [.flying,
  whenever (.gainsLife .you) (grow (field (.tribe .angel &&& .yours)))]
defcard 202 "Rescue Girl, First Responder" "{2}{W}" "Legendary Creature — Human Cleric" 1/3 [.flying,
  .activated { cost := [.tap], body := Body.of (.toHand T) [tgt (.yours &&& .other)], yourTurnOnly := true }]
defcard 203 "Saheeli, Consul of Oversight" "{3}{W}{W}" "Legendary Creature — Human Advisor" 4/4 [.flying,
  whenever scriesOrSurveils (make 1 thopter11) (perTurn := some 1)]
defcard 204 "Teyo, Lightshield Expert" "{1}{W}" "Legendary Creature — Human Cleric" 1/1 [.flash,
  etb (gain T [.has .hexproof] >> .whenC (.isA (.target 0) .creature) (grow T) >>
    .whenC (.isA (.target 0) .planeswalker) (.putCounters T .loyalty 1)) [tgt .yours]]
defcard 205 "Thalia, the Survivor" "{3}{W}" "Legendary Creature — Human Soldier" 3/4 [.lifelink,
  static (.spellCost .opponents .noncreature (.more 1))]
defcard 206 "Tomik, Orzhov Lawmage" "{1}{W}" "Legendary Creature — Human Advisor" 2/1 [.flying,
  teamHas walkers [.addAbility (selfHas [.quality (.attackedByAtMost 1)])],
  act [.tap] (gain T [.has .flying]) [tgt (.creature &&& .withP1P1)]]
defcard 207 "Way of the Healer" "{3}{W}" "Legendary Enchantment" [etb (Act.empowerJace 5),
  walkersCan (-2) (make 1 cadet >> surveil 1)]
defcard 208 "Way of the Mentor" "{2}{W}" "Legendary Enchantment" [etb (Act.empowerJace 5),
  whenever (.gainsLife .you) (.putCounters (field walkers) .loyalty 1)]
defcard 209 "Yoshimaru, Beloved Companion" "{2}{W}" "Legendary Creature — Dog" 2/2 [
  static (.replacement (.putCounters .mine (some .p1p1) (.plus 1))),
  act [.mana (mana! "{6}")] (grow T) [tgt (.creature &&& .legendary)]]
defcard 210 "Yuriko, Blade of the Mighty" "{3}{W}" "Legendary Creature — Human Samurai" 2/3 [
  static (.player .each (.cantCast .any)) .duringCombat, static (.cantActivate .any true) .duringCombat,
  whenever (.attacksPlayerAlone .mine) (gain (.ref .event) [.has .doubleStrike])]

end MTG.Cards.FRA
