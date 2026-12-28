import MTG.Cards.FDN.ExtraWUB
import MTG.Cards.TMT.Tokens

/-! # Teenage Mutant Ninja Turtles: red cards -/

namespace MTG.Cards.TMT
open Filter Ability

defcard 85 "Bot Bashing Time" "{3}{R}" "Sorcery" [spell (damageTo T 6 >> FDN.exileIfItDies T) [tgt .creature]]
defcard 86 "Broadcast Takeover" "{2}{R}{R}{R}" "Sorcery" [
  spell (gain (field (.artifact &&& .theirs)) [.control .you] >> .note 0 >> .untap it >>
    gain (.ref (.noted 0)) [.has .haste])]
defcard 87 "Casey Jones, Jury-Rig Justiciar" "{1}{R}" "Legendary Creature — Human Berserker" 2/1 [.haste,
  etb (.dig 4 .artifact 1)]
defcard 88 "Casey Jones, Vigilante" "{1}{R}{R}" "Legendary Creature — Human Berserker" 4/3 [
  etb (.draw .you 3 >> .delayed (.begins .upkeep .you) (Body.of (.discard .you 3 (how := .random))))]
defcard 89 "Cool but Rude" "{1}{R}" "Enchantment — Class" ([whenever (.playerAttacks .you .creature 1) ECL.rummage] ++
  classLevel 2 [.mana (mana! "{1}{R}")] [whenever (.discards .you .any) (damageEach .opponents 2)] ++
  classLevel 3 [.mana (mana! "{1}{R}")] [
    whenever (.becomes "level 3" .self) (.search .you .any 1 .hand >> .discard .you 1 (how := .random))])
defcard 90 "General Traag, Heart of Stone" "{3}{R}{R}" "Legendary Artifact Creature — Elemental Soldier" 4/3 [
  .trample, etb (.mayDo .you (.sacrifice .you 1 (.artifact &&& .other))
    (.whenYouDo (Body.of (damageTo T 4) [tgt .creature])) .skip)]
defcard 91 "Hard-Won Jitte" "{1}{R}" "Artifact — Equipment" [
  attachedHas [.has .doubleStrike], .equip (mana! "{2}")]
defcard 92 "Improvised Arsenal" "{1}{R}" "Artifact — Equipment" [
  attachedGets (countField (.artifact &&& .yours)) 0,
  act [.mana (mana! "{4}{R}")] (.createCopy .you 1 .self), .equip (mana! "{R}")]
defcard 93 "Jennika's Technique" "{2}{R}" "Instant" [sneak (mana! "{R}"), spell (damageTo (field .creature) 2)]
defcard 94 "Manhole Missile" "{1}{R}" "Instant" [
  spell (damageTo T 3 >> .mayDo .you (.chooseObjects .you .hand .owned 1 1 >> .toLibrary it .bottom)
    (.draw .you 1) .skip) [tgt .creature]]
defcard 95 "Mouser Attack!" "{1}{R}" "Instant" [
  spellModes [mode (make 1 robot11), mode (pump T 3 0 [.has .firstStrike]) [tgt .creature]]]
defcard 96 "Mouser Foundry" "{1}{R}" "Artifact" [comesOrGoes (make 1 robot11),
  act [.mana (mana! "{4}{R}"), .sacrificeSelf] (damageTo T 3) [tgt .creature]]
defcard 97 "Mutant Town Musicians" "{2}{R}" "Creature — Mutant Bard Performer" 2/4 [.trample,
  alliance (pump me 1 0)]
defcard 98 "Null Group Biological Assets" "{2}{R}" "Creature — Mutant Mercenary" 3/1 [
  selfHas [.has .firstStrike] (cond := .yourTurn), attacks ECL.rummage]
defcard 99 "Old Hob, Alleycat Blues" "{4}{R}" "Legendary Creature — Cat Mutant Rebel" 4/4 [
  atYour .beginCombat (make 1 mutant22 >> .note 0 >> gain it [.has .haste] >>
    .delayed (.begins .endStep .each) (Body.of (.destroy (.ref (.noted 0))))),
  act [.mana (mana! "{1}{W}")] (gain T [.has .indestructible]) [tgt (.creature &&& .attacking &&& .token)]]
defcard 100 "Purple Dragon Punks" "{1}{R}" "Creature — Human Rogue" 2/2 [
  act [.tap] (.addMana (.exactly [.color .red]) { onlyCast := some .artifact, orActivate := some .any })]
defcard 101 "Raphael, Most Attitude" "{3}{R}" "Legendary Creature — Mutant Ninja Turtle" 4/3 [.menace,
  alliance (.may (.exileTop .you 1)),
  attacks (.mayPlayAny (.exiledWith .self) { playIt with single := true } .endOfTurn)]
defcard 102 "Raphael, Ninja Destroyer" "{2}{R}{R}" "Legendary Creature — Mutant Ninja Turtle" 4/4 [
  selfHas [.quality .mustBeBlocked],
  whenever (.isDealtDamage (some .self) none none) (.addMana (.many .eventAmount (.color .red)) { untilEndOfTurn := true })]
defcard 103 "Raphael, the Nightwatcher" "{2}{R}{R}" "Legendary Creature — Mutant Ninja Turtle" 2/3 [
  sneak (mana! "{1}{R}{R}"), teamHas (.mine &&& .attacking) [.has .doubleStrike]]
defcard 104 "Raphael, Tough Turtle" "{1}{R}" "Legendary Creature — Mutant Ninja Turtle" 1/3 [
  alliance (damageEach .target 1) [tgtOpponent]]
defcard 105 "Raphael's Technique" "{4}{R}{R}" "Instant" [sneak (mana! "{2}{R}"),
  spell (.eachMay .each (.discardHand .current >> .draw .current 7))]
defcard 106 "Ravenous Robots" "{1}{R}" "Artifact Creature — Robot" 2/1 [
  whenever (.casts .you .artifact) (make 1 robot11),
  act [.mana (mana! "{R}"), .tap] (gain (field (.mine &&& .token)) [.has .haste])]
defcard 107 "Rock Soldiers" "{3}{R}" "Artifact Creature — Elemental Soldier" 4/3 [
  etb (.destroy T) [upTo 1 (.artifact &&& .noncreature)]]
defcard 108 "Slash, Reptile Rampager" "{3}{R}{R}" "Legendary Creature — Mutant Berserker Turtle" 7/5 [
  alliance (damageEach .opponents 2), attacks (make 1 mutant22)]
defcard 109 "Spicy Oatmeal Pizza" "{2}{R}" "Artifact — Food" [
  etb (.damageParts .self [(some T, some .target, 4), (none, some .you, 3)]) [anyTarget], eatIt]
defcard 110 "Wingnut, Bat on the Belfry" "{1}{R}" "Legendary Creature — Bat Mutant" 1/2 [
  alliance (.choose .you "flying" (gain me [.has .flying]) "menace or haste"
    (.choose .you "menace" (gain me [.has .menace]) "haste" (gain me [.has .haste]))),
  attacks (pump (field (.creature &&& .attacking &&& .other)) 1 0)]
defcard 111 "Zog, Triceraton Castaway" "{4}{R}" "Legendary Creature — Dinosaur Soldier" 5/4 [.reach, .trample,
  etb (gain T [.quality .cantBlock]) [tgt .creature], .cycling (mana! "{2}") (ECL.landType .mountain)]

end MTG.Cards.TMT
