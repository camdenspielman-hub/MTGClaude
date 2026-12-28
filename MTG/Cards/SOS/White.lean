import MTG.Cards.Registry
import MTG.Cards.SOS.Tokens

/-! # Secrets of Strixhaven: white cards -/

namespace MTG.Cards.SOS
open Filter Ability
open ECL (alsoPay fromYard)

defcard 6 "Ajani's Response" "{4}{W}" "Instant" [
  costsLess 3 (.isA .self (.targeting (.creature &&& .tapped))), spell (.destroy T) [tgt .creature]]
defcard 7 "Antiquities on the Loose" "{1}{W}{W}" "Sorcery" [
  spell (make 2 spirit22 >> .whenC (.wasCast &&& ~~~.wasCastFromHand) (grow (field (.tribe .spirit &&& .yours)))),
  .flashback [.mana (mana! "{4}{W}{W}")]]
defcard 8 "Ascendant Dustspeaker" "{4}{W}" "Creature — Orc Cleric" 3/4 [.flying,
  etb (grow T) [tgt (.mine &&& .other)], atYour .beginCombat (.exile T) [tgtIn .graveyard .any 0 1]]
defcard 9 "Daydream" "{W}" "Sorcery" [
  spell (.exile T >> .toBattlefield it (counters := [(.p1p1, 1)])) [tgt .mine], .flashback [.mana (mana! "{2}{W}")]]
defcard 10 "Dig Site Inventory" "{W}" "Sorcery" [
  spell (grow T >> gain T [.has .vigilance]) [tgt .mine], .flashback [.mana (mana! "{W}")]]
defcard 11 "Eager Glyphmage" "{3}{W}" "Creature — Cat Cleric" 3/3 [etb (make 1 inkling11)]
defcard 12 "Elite Interceptor" "{W}" "Creature — Human Wizard" 1/2 [entersPrepared]
  prepare "Rejoinder" "{1}{W}" "Sorcery" [
    spell (.may (.choose .you "tap" (.tap T) "untap" (.untap T)) >> .draw .you 1) [tgt .creature]]
defcard 13 "Emeritus of Truce" "{1}{W}{W}" "Creature — Cat Cleric" 3/3 [
  etb (.create .target 1 inkling11 >> .eachPlayer .opponents
    (.whenC (.cmp (countField (.creature &&& .controlledBy .current)) .gt (countField .mine)) prepareMe)) [tgtPlayer]]
  prepare "Swords to Plowshares" "{W}" "Instant" [
    spell (.exile T >> .gainLife (.controller .target) (.stat .power .target)) [tgt .creature]]
-- GAP 14 Ennis, Debate Moderator
defcard 15 "Erode" "{W}" "Instant" [
  spell (.destroy T >> .mayDo (.controller .target)
    (.search (.controller .target) .basicLand 1 .battlefield (tapped := true)) .skip .skip)
    [tgt (.creature ||| .planeswalker)]]
-- GAP 16 Graduation Day
defcard 17 "Group Project" "{1}{W}" "Sorcery" [spell (make 1 spirit22), .flashback [.tapOthers 3 .creature]]
defcard 18 "Harsh Annotation" "{1}{W}" "Instant" [
  spell (.destroy T >> .create (.controller .target) 1 inkling11) [tgt .creature]]
defcard 19 "Honorbound Page" "{3}{W}" "Creature — Cat Cleric" 3/3 [.firstStrike, entersPrepared]
  prepare "Forum's Favor" "{W}" "Sorcery" [spell (pump T 1 0 [.has .flying]) [tgt .creature]]
-- GAP 20 Informed Inkwright
-- GAP 21 Inkshape Demonstrator
defcard 22 "Interjection" "{W}" "Instant" [spell (pump T 2 2 [.has .firstStrike]) [tgt .creature]]
-- GAP 23 Joined Researchers
-- GAP 24 Owlin Historian
defcard 25 "Practiced Offense" "{2}{W}" "Sorcery" [
  spell (grow (field (.creature &&& .controlledBy .target)) >>
    .choose .you "double strike" (gain T2 [.has .doubleStrike]) "lifelink" (gain T2 [.has .lifelink]))
    [tgtPlayer, tgt .creature],
  .flashback [.mana (mana! "{1}{W}")]]
-- GAP 26 Primary Research
defcard 27 "Quill-Blade Laureate" "{1}{W}" "Creature — Human Cleric" 1/1 [.doubleStrike, entersPrepared]
  prepare "Twofold Intent" "{1}{W}" "Sorcery" [spell (pump T 1 0 [.has .doubleStrike]) [tgt .creature]]
defcard 28 "Rapier Wit" "{1}{W}" "Instant" [
  spell (.tap T >> .whenC .yourTurn (.putCounters T .stun 1) >> .draw .you 1) [tgt .creature]]
-- GAP 29 Rehearsed Debater
defcard 30 "Restoration Seminar" "{5}{W}{W}" "Sorcery — Lesson" [
  spell (.toBattlefield T) [fromYard (.nonland &&& .permanentCard)], .kw .paradigm]
defcard 31 "Shattered Acolyte" "{1}{W}" "Creature — Dwarf Warlock" 2/2 [.lifelink,
  act [.mana (mana! "{1}"), .sacrificeSelf] (.destroy T) [tgt (.artifact ||| .enchantment)]]
defcard 32 "Soaring Stoneglider" "{2}{W}" "Creature — Elephant Cleric" 4/3 [
  alsoPay (.either (.exileFrom .graveyard 2 .any) (.mana (mana! "{1}{W}"))), .flying, .vigilance]
defcard 33 "Spiritcall Enthusiast" "{2}{W}" "Creature — Cat Cleric" 3/3 [
  whenever (.oneOrMore (.enters (.token &&& .yours))) prepareMe]
  prepare "Scrollboost" "{1}{W}" "Sorcery" [spell (pump T 2 2) [tgt .creature 1 2]]
defcard 34 "Stand Up for Yourself" "{2}{W}" "Instant" [spell (.destroy T) [tgt (.creature &&& .powerGE 3)]]
-- GAP 35 Stirring Hopesinger
defcard 36 "Stone Docent" "{1}{W}" "Creature — Spirit Chimera" 3/1 [
  fromGrave [.mana (mana! "{W}"), .exileSelf] (.gainLife .you 2 >> surveil 1) (sorcerySpeed := true)]
defcard 37 "Summoned Dromedary" "{3}{W}" "Creature — Spirit Camel" 4/3 [.vigilance,
  fromGrave [.mana (mana! "{1}{W}")] (.toHand me) (sorcerySpeed := true)]

end MTG.Cards.SOS
