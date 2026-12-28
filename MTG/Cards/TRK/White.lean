import MTG.Cards.Registry
import MTG.Cards.TRK.Tokens

/-! # Star Trek: white cards -/

namespace MTG.Cards.TRK
open Filter Ability

defcard 1 "70,000 Light-Years from Home" "{1}{W}" "Sorcery" [
  spell (.exile T >> .mayDo (.controller (.target 0)) (.search (.controller (.target 0)) .basicLand 1 .hand) .skip .skip)
    [tgt (.creature ||| spacecraft)]]
defcard 2 "Andromedan Automatons" "{2}{W}" "Artifact Creature — Android" 3/1 [
  etb (.may (.search .you (.named "Andromedan Automatons") anyNumber .hand))]
defcard 3 "Antagonist Incorporator" "{1}{W}" "Artifact Creature — Borg" 2/3 [
  machinesHit (.mayPay .you [.mana (mana! "{1}")] (make 1 borg11) .skip)]
defcard 4 "Assembly Specialist" "{1}{W}" "Artifact Creature — Borg" 1/1 [etb (make 1 borg11)]
defcard 5 "Brad Boimler, Eager Ensign" "{1}{W}" "Legendary Creature — Human Officer" 2/2 [.lifelink,
  whenever (.taps .self) (.replace (.putCounters .yours none (.plus 1)) .endOfTurn)]
defcard 6 "Captain Benjamin Sisko" "{1}{W}" "Legendary Creature — Human Officer" 2/2 [
  atYour .endStep (make (.deeds .faceDilemma .you) officer11),
  act [.mana (mana! "{2}{W}{U}{B}{R}{G}"), .tap] (.exileTop .you 5 >>
    .castFree (.only it (.mvLE (countField (.tribe .officer &&& .yours)))) anyNumber)]
defcard 7 "Captain Jean-Luc Picard" "{2}{W}" "Legendary Creature — Human Officer" 2/3 [
  teamGets (.other &&& .mine) 1 1,
  whenever (.casts .you (.creature ||| spacecraft)) (make 1 officer11),
  act [.tapOthers 7 (.tribe .officer)] (.find .you spacecraft 1 >>
    .toBattlefield it (counters := [(charge, 7)]) >> .shuffle .you)]
defcard 8 "Command Decision" "{1}{W}" "Sorcery" [
  spellModes [mode (.destroy T) [tgt (.creature &&& .powerGE 4)], mode (.draw .you 1)]]
defcard 9 "Command Subadjunct" "{W}" "Artifact Creature — Borg" 2/1 [teamHas machines [.has .vigilance]]
defcard 10 "Conquest Mission" "{2}{W}" "Enchantment" [
  whenever (.enters (.nontoken &&& .artifact &&& .yours))
    (.putCounters me quest 1 >> make (.ite (quests 6) 2 1) borg11)]
defcard 11 "Deanna Troi, Psychic Counsel" "{1}{W}" "Legendary Creature — Betazoid Human Advisor" 2/2 [
  static (.replacement (.entersWithCounters (.other &&& .mine) .p1p1 1))]
defcard 12 "DOT-7 Repair Squad" "{3}{W}" "Artifact Creature — Robot" 3/3 [.flying,
  .activated { cost := [.mana (mana! "{1}{W}")], body := Body.of (.untap T) [tgt .creature]
               sorcerySpeed := true, perTurn := some 1 }]
defcard 13 "Dr. Beverly Crusher" "{2}{W}" "Legendary Creature — Human Doctor" 2/2 [
  static (.extraTrigger (some (.gainsLife .you)) .yours), whenever (.gainsLife .you) (grow me)]
-- GAP 14 Dr. McCoy, Surly Surgeon
defcard 15 "Emergency Medical Hologram" "{W}" "Artifact Creature — Illusion Doctor" 0/1 [
  etb (grow T >> .gainLife .you 1) [tgt .creature]]
defcard 16 "Excalbian Gamemaster" "{5}{W}" "Creature — Excalbian" 6/6 [
  etb (make newWorlds officer11), whenever (.dies (.self ||| .mine)) (grow T) [tgt .mine]]
defcard 17 "Federation Field Medic" "{3}{W}" "Creature — Human Doctor" 3/2 [.vigilance,
  wheneverModes (.enters .self) [mode (grow T >> gain T [.has .vigilance]) [tgt .creature],
    mode (.whenC (youControl .anyCounter) (.draw .you 1))]]
defcard 18 "Federation Resupply" "{1}{W}" "Sorcery" [
  spell (.search .you (.subtype (.enchantment .aura) ||| equipment ||| spacecraft) 1 .hand), beamUp (mana! "{3}{W}")]
defcard 19 "Free Borg Revolutionaries" "{3}{W}{W}" "Artifact Creature — Borg Rebel" 4/5 [
  etb (pump (field .mine) 1 1), .cycling (mana! "{2}") .basicLand]
defcard 20 "Ghost of Illyria" "{3}{W}" "Creature — Elemental Spirit" 3/3 [.flying,
  etb (blink T) [upTo 1 (.other &&& .nonland &&& .yours)]]
defcard 21 "Hologram Janeway" "{2}{W}" "Legendary Artifact Creature — Illusion Officer" 3/3 [
  attackInForce (grow T) [tgt .creature]]
defcard 22 "Malfunctioning Holodeck" "{2}{W}" "Artifact" [.ward [.mana (mana! "{2}")],
  etb (.exileUntilLeaves T) [tgt (.nonland &&& .theirs)]]
defcard 23 "The Measure of a Man" "{2}{W}" "Enchantment — Saga" [
  chapter [1] (.exile T) [upTo 1 (.nontoken &&& (.artifact ||| .creature))],
  chapter [2] (Act.investigate 1),
  chapter [3] (.toBattlefield (.all .exile (.exiledWith .self)) >> .gainLife .you 2)]
-- GAP 24 Miles O'Brien, Transporter Ops
defcard 25 "The Needs of the Many" "{1}{W}" "Instant" [ECL.alsoPay (.sacrifice 1 .creature),
  spell (gain (field .mine) [.has .hexproof, .has .indestructible] >> .playerGets .you .hexproof .endOfTurn >>
    .replace (.damage .any none (some .you) none .prevent) .endOfTurn >> .exile me)]
defcard 26 "Oberth-Class Starship" "{1}{W}" "Artifact — Spacecraft" ([
  etb (.search .you (.basicLand &&& ECL.landType .plains) 1 .hand)] ++ ship 6 2 2)
-- GAP 27 Peace in Our Time
-- GAP 28 Pet Sehlat
defcard 29 "Picard, Leading by Example" "{1}{W}" "Legendary Creature — Human Officer" 2/2 [
  actSorcery [.mana (mana! "{1}"), .tap] (pump T (.stat .power .self) (.stat .power .self)) [tgt (.other &&& .creature)]]
defcard 30 "Primary Unimatrix Adjunct" "{3}{W}" "Artifact Creature — Borg" 2/3 [teamHas machines [.has .doubleStrike]]
defcard 31 "Pure Energy" "{1}{W}" "Sorcery" [
  spell (.distributeCounters 0 .p1p1) [{ tgt .creature 1 2 with divide := some 2 }], beamUp (mana! "{2}{W}")]
defcard 32 "Rutherford, Upgraded Ensign" "{2}{W}" "Legendary Creature — Human Artificer" 2/2 [etb (.dig 6 .artifact 1),
  whenever (.casts .you spacecraft) (grow T) [tgt .creature]]
-- GAP 33 Saavik, Stoic Student
defcard 34 "Set Phasers to . . ." "{W}" "Instant" [
  spellModes [mode (stun T) [tgt .creature], mode (damageTo T 3) [tgt (.creature &&& .attacking)]]]
defcard 35 "Shields Up!" "{1}{W}" "Instant" [
  spell (gain T [.has .hexproof, .has .indestructible] >> .whenC (.isA (.target 0) .creature) (grow T))
    [tgt ((.artifact ||| .creature) &&& .yours)]]
defcard 36 "Shuttle Ace" "{4}{W}" "Creature — Kelpien Pilot" 4/4 [selfHas [.has .flying] .yourTurn,
  whenever (.taps .self) (.gainLife .you 2)]
-- GAP 37 Sulu, Space Swashbuckler
defcard 38 "Tactical Officer" "{1}{W}" "Creature — Human Officer" 2/1 [attackInForce (grow me >> .untap me)]
defcard 39 "Test of Conviction" "{1}{W}" "Sorcery" [
  spellModes [mode (grow (field .mine)), mode (.draw (.target 0) 1 >> .draw .you 2) [tgtOpponent]]]
defcard 40 "There's Coffee in that Nebula" "{1}{W}" "Sorcery" [
  spell (.dig 5 (ECL.landType .plains ||| (.nonland &&& .permanentCard &&& .mvLE 3)) 1), beamUp (mana! "{2}{W}")]
defcard 41 "Troubling Tribbles" "{2}{W}" "Creature — Tribble" 0/1 [selfHas [.quality .cantBlock],
  atYour .upkeep (.createCopy .you 1 .self)]
defcard 42 "Una Chin-Riley, Number One" "{4}{W}" "Legendary Creature — Illyrian Officer" 4/5 [
  attackInForce (pump T 2 0 [.has .firstStrike]) [tgt (.creature &&& .attacking)]]
defcard 43 "U.S.S. Enterprise-A, Free Spirit" "{3}{W}{W}" "Legendary Artifact — Spacecraft" ([.ward [.mana (mana! "{2}")],
  etb (make 3 officer11)] ++ ship 6 5 5 [.flying, .lifelink])
defcard 44 "U.S.S. Excelsior, Cutting Edge" "{3}{W}" "Legendary Artifact — Spacecraft" ([
  etb (.destroy T) [tgt (.enemy &&& .tapped)]] ++ ship 8 4 4)
defcard 45 "Vexing Drone" "{1}{W}" "Artifact Creature — Borg" 2/2 [etb (.tap T) [tgt .enemy]]

end MTG.Cards.TRK
