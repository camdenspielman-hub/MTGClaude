import MTG.Cards.Registry
import MTG.Cards.FRA.Tokens
import MTG.Cards.MSH.Red

/-! # Reality Fracture: red cards -/

namespace MTG.Cards.FRA
open Filter Ability

defcard 72 "Ajani's Anguish" "{X}{R}" "Enchantment" [etb (damageAny .x) [anyTarget], teamHas .mine [.has .trample]]
defcard 73 "Artifist Acumen" "{R}" "Sorcery" [spell (gain (field .mine) [.has .firstStrike] >> .draw .you 1)]
defcard 74 "Awaken the Inferno" "{4}{R}" "Sorcery" [
  spell (damageTo T 6 >> grow T2) [tgt (cp &&& .theirs), upTo 1 .mine], basicLandcycling2]
reprint 75 "Blazing Crescendo"
defcard 76 "Chandra's Emberling" "{2}{R}" "Creature — Gremlin Elemental" 2/2 [.haste,
  whenever (.casts .you .noncreature) (grow me)]
defcard 77 "Command the Stage" "{2}{R}" "Sorcery" [
  spell (make 1 cadet >> grow (field (.tribe .wizard &&& .token &&& .yours &&& ~~~(.is .it)))),
  .triggered { event := .begins .upkeep .each, zones := [.graveyard], body := Body.of (.toHand me)
               cond := .cmp (.happenedLastTurn (.isDealtDamage none (some .opponents) (some false))) .ge 1 }]
defcard 78 "Craterclaw Colossus" "{4}{R}{R}{R}" "Artifact Creature — Beast Construct" 5/5 [.haste,
  etb (pump (field .mine) (countField (.artifact &&& .yours)) 0 [.has .trample])]
defcard 79 "Curse-Marred Demon" "{2}{R}{R}" "Creature — Demon" 4/4 [.flying, .trample,
  etb (.search .you .any 1 .hand >> .discard .you 1 .any .random)]
defcard 80 "Draconic Visitor" "{3}{R}{R}" "Creature — Dragon" 5/5 [.flying, static (.replacement (.tokensAre .artifact dragon55))]
defcard 81 "Eardrum Rattler" "{1}{R}" "Creature — Human Bard" 2/2 [
  act [.mana (mana! "{1}"), .tap] (gain T [.quality .cantBeBlocked]) [tgt (.mine &&& .other &&& .powerLE 2)]]
defcard 82 "Essence Burn" "{1}{R}" "Instant" [
  spell (damageTo T 5 >> exileIfItDies T) [tgt (cp &&& (.color .black ||| .color .green))]]
defcard 83 "Face Yourself" "{5}{R}{R}" "Sorcery" [
  spell (.consider (field (.creature &&& .controlledBy (.target 0))) >> .createCopy .you 1 .it [.has .haste,
    .addAbility (whenever (.begins .endStep .each) (.sacrificeThose me) (cond := ~~~(youControl .planeswalker)))]) [tgtPlayer]]
defcard 84 "Fulminous Forte" "{2}{R}" "Instant" [
  spellModes [mode (damageTo (field (cp &&& .theirs)) 1), mode (damageTo T 5) [tgt cp]]]
defcard 85 "Hallway Heckler" "{2}{R}" "Creature — Elemental Sorcerer" 2/3 [prepared,
  act [.tap, .discard 1 .any] (.draw .you 1)]
  prepare "Vicious Verse" "{B/R}" "Sorcery" viciousVerse
defcard 86 "Heartstring Puller" "{3}{R}" "Creature — Elf Sorcerer" 3/1 [.trample, etb (make 1 cadet)]
defcard 87 "Identity Echo" "{2}{R}" "Enchantment" [
  actSorcery [.mana (mana! "{3}{R}")] (.exile T >> .revealUntil .you cp .battlefield .library) [tgt (cp &&& .yours)]]
defcard 88 "Master of Barbs" "{1}{R}" "Creature — Lizard Bard" 2/1 [.menace,
  whenever (.oneOrMore (.dealsDamage .any none (some .opponents) (some false))) (pump (field .mine) 1 0)]
defcard 89 "No Admittance" "{1}{R}" "Sorcery" [spell (damageAny 3 >> Act.empowerJace 1) [anyTarget]]
defcard 90 "Pompous Battlemage" "{R}" "Creature — Goblin Sorcerer" 1/1 [.prowess, prepared]
  prepare "Improvised Act" "{R}" "Sorcery" [spell (.mayDo .you (.discard .you 1) (.draw .you 1) .skip)]
defcard 91 "Pyre Rhymer" "{1}{R}{R}" "Creature — Elemental Sorcerer" 3/3 [.prowess, prepared]
  prepare "Molten Tide" "{R}" "Instant" [
    spell (.delayed (.tapsForMana .you (landType .mountain)) (Body.of (.addMana (.exactly [.color .red])))
      (once := false) .endOfTurn)]
defcard 92 "Skilled Battlecarver" "{1}{R}" "Creature — Human Warrior" 2/1 [selfHas [.has .firstStrike] .yourTurn,
  act [.mana (mana! "{1}{R}")] (pump me 1 0)]
defcard 93 "Stingcaster Mage" "{1}{R}" "Creature — Human Wizard" 2/1 [.haste,
  etb (gain T [.flashbackForManaCost]) [fromYard .instantOrSorcery]]
defcard 94 "Tether Technician" "{4}{R}" "Creature — Minotaur Artificer" 4/5 [.reach,
  etb (.mayPay .you [.discard 1 .any] (.whenYouDo (Body.of (damageAny 2) [anyTarget])) .skip)]
defcard 95 "Violent Echoes" "{2}{R}{R}" "Instant" [
  spell (damageTo T 6 >> .whenC (.cmp .excess .ge 1) (Act.empowerJace .excess)) [tgt cp]]
defcard 96 "Wrath of the Bloodmane" "{2}{R}" "Instant" [costsLess 1 (youControl (.creature &&& .legendary)),
  spell (damageTo T 4) [tgt cp]]
defcard 242 "Ajani Unrelenting" "{4}{R}{R}" "Legendary Planeswalker — Ajani" loyalty 5 [
  whenever (.does .you .useLoyalty) (make 1 cadet), loyalty 1 (pump (field .mine) 1 0 [.has .haste]),
  loyalty (-2) (.discardHand .you >> .draw .you (countField .mine)),
  loyalty (-3) (damageTo (field (.creature &&& ~~~(.token &&& .yours))) 4)]
defcard 243 "Arni, Renowned Champion" "{3}{R}" "Legendary Creature — Human Berserker" 1/5 [.trample,
  whenever (.enters (.mine &&& .other)) (pump me (.stat .power .event) 0)]
defcard 244 "Chandra, Torch of Defiance" "{2}{R}{R}" "Legendary Planeswalker — Chandra" loyalty 4 [
  loyalty 1 (.exileTop .you 1 >> .castFree it 1 { cost := .normal } >>
    .whenC (.cmp .thatMuch .eq 0) (damageEach .opponents 2)),
  loyalty 1 (.addMana (.exactly [.color .red, .color .red])), loyalty (-3) (damageTo T 4) [tgt .creature],
  loyalty (-7) (.emblem .you [whenever (.casts .you .any) (damageAny 5) [anyTarget]])]
defcard 245 "Gallia, the Merrymaker" "{1}{R}" "Legendary Creature — Satyr" 2/1 [.haste,
  teamHas (.mine &&& .other &&& .withP1P1) [.has .haste],
  act [.mana (mana! "{1}{R}"), .tap] (grow T) [tgt (.creature &&& .arrivedThisTurn)]]
defcard 246 "Jiang Yanggu, Alone" "{4}{R}" "Legendary Creature — Human Berserker" 4/4 [.menace,
  whenever (.attacksPlayerAlone .mine)
    (.discard .you 1 >> .draw .you 1 >> grow (.ref .event) (.happened (.discards .you .any)))]
defcard 247 "Kiora of Fire and Ashes" "{4}{R}{R}" "Legendary Creature — Merfolk Noble" 2/2 [
  etb (make 1 dragon55), act [.mana (mana! "{8}")] (make 1 dragon55)]
defcard 248 "Koth, the Geomancer" "{2}{R}" "Legendary Creature — Human Warrior" 3/2 [.reach,
  landfall (damageEach .opponents 1 >>
    .whenC (.isA .event (landType .mountain)) (.addMana (.exactly [.color .red])))]
defcard 249 "Marwyn, the Clearcutter" "{R}" "Legendary Creature — Elf Warrior" 2/1 [
  act [.mana (mana! "{2}"), .tap, .sacrifice 1 (.artifact ||| .land)] (.draw .you 1)]
defcard 250 "Pia, Determined Rebuilder" "{2}{R}" "Legendary Creature — Human Artificer" 2/2 [etb (make 1 thopter11),
  act [.mana (mana! "{5}{R}")] (pump T (countField (.artifact &&& .yours)) 0) [tgt .creature]]
defcard 251 "Samut, Hazoret's Champion" "{1}{R}" "Legendary Creature — Human Warrior Cleric" 2/2 [
  teamHas .mine [.has .haste]]
defcard 252 "Tetsuko Umezawa, Pursuer" "{3}{R}" "Legendary Creature — Human Mercenary" 2/4 [.doubleStrike, .prowess,
  whenever (.blocks (.enemy &&& (.powerLE 1 ||| .stat .toughness .le 1))) (damageEach (.controller .event) 1)]
defcard 253 "Tomik, Izzet Sparkmage" "{1}{R}" "Legendary Creature — Human Wizard" 1/2 [.prowess,
  static (.replacement (.damage .yours (some .theirs) (some .opponents) (some false) (.change (.plus 1))))]
defcard 254 "Way of the Pyromancer" "{1}{R}" "Legendary Enchantment" [etb (Act.empowerJace 2),
  walkersCan 1 (.addMana (.exactly [.color .red]))]
defcard 255 "Way of the Warlord" "{2}{R}" "Legendary Enchantment" [etb (Act.empowerJace 5),
  walkersCan (-4) (.damage .self (some T) (some (.target 1)) 2) [upTo 1 cp, tgtPlayer]]
defcard 256 "Winter, Team Player" "{4}{R}" "Legendary Creature — Human Warrior" 3/3 [.kw .convoke,
  whenever (.casts .you .noncreature) (pump (field .mine) 1 0)]

end MTG.Cards.FRA
