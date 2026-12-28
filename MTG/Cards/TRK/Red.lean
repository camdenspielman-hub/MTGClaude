import MTG.Cards.Registry
import MTG.Cards.TRK.Tokens

/-! # Star Trek: red cards -/

namespace MTG.Cards.TRK
open Filter Ability

defcard 137 "Academy Instructor" "{2}{R}" "Creature — Bolian Officer" 0/3 [
  selfGets (countField (.tribe .officer &&& .token &&& .yours)) 0,
  whenever (.casts .you .noncreature) (make 1 officer11)]
defcard 138 "Beckett Mariner, Impetuous Ensign" "{1}{R}" "Legendary Creature — Human Officer" 2/1 [.firstStrike,
  whenever (.taps .self) (.putCounters me (.named "promotion") 1 >>
    .whenC (.cmp (.counters (.named "promotion") .self) .ge 3)
      (.removeCounters me (.named "promotion") (.counters (.named "promotion") .self) >> damageEach .opponents 2))]
defcard 139 "Boarding Action" "{1}{R}" "Sorcery" [spell (make 1 klingon21), beamUp (mana! "{2}{R}")]
defcard 140 "Brazen Bluff" "{R}{R}" "Instant" [
  spell (.mayDo (.controller (.target 0)) (.exile T) .skip
    (.castFree (.all .hand .owned) 1 { cost := .free, filter := .noncreature })) [tgtSpell (.noncreature &&& .theirs)]]
defcard 141 "Cantankerous Captain" "{2}{R}" "Creature — Tellarite Officer" 2/3 [
  atYour .beginCombat (pump T 1 0 >> .whenC inForce (gain T [.has .menace])) [tgt .mine]]
defcard 142 "Captain James T. Kirk" "{2}{R}" "Legendary Creature — Human Officer" 2/2 [
  whenModes (.either (.enters .self) (.attacks .self)) (hi := .ite (.cmp (.count (.all .hand .owned)) .eq 0) 3 1)
    [mode (.discard .you 1 >> .draw .you 1), mode (make 1 officer11), mode (pump (field .mine) 1 0)]]
defcard 143 "Captain Michael Burnham" "{2}{R}" "Legendary Creature — Human Officer" 3/3 [.trample,
  landfall (damageEach .opponents 1 >> .whenC (.cmp .timesResolved .eq 2) (grow me))]
defcard 144 "Captain's Tutelage" "{1}{R}" "Enchantment — Aura" [.flash, .enchant .creature,
  etb (gain (.ref .attached) [.has .firstStrike]), attachedGets 2 0]
defcard 145 "D-7 Battle Cruiser" "{1}{R}" "Artifact — Spacecraft" [
  .kw .station, .stationed 3 [atYour .beginCombat raider], .stationed 8 [.flying] (some (3, 3))]
defcard 146 "Dahar Master" "{3}{R}" "Creature — Klingon Warrior" 4/3 [
  etb (.mayPay .you [.sacrifice 1 (.other &&& .nonland)] (.whenYouDo (Body.of (damageAny 2) [anyTarget])) .skip)]
defcard 147 "Dominion Infiltration" "{X}{R}{R}{R}" "Sorcery" [
  spell (.createCopy .you 1 (.target 0) [.has .changeling] >> .note 0 >> .modify it [.has .haste] .forever >>
    .delayed (.begins .endStep .each) (Body.of (.exile (.ref (.noted 0))))) [tgt .enemy .x .x]]
defcard 148 "Encounter the Unknown" "{1}{R}{R}" "Instant" [
  spellModes [mode (impulse 2 .endOfYourNextTurn), mode (.damage .self (some (field .creature)) (some .each) 2)]]
defcard 149 "Erica Ortegas, Plucky Pilot" "{3}{R}" "Legendary Creature — Human Pilot" 3/3 [.haste,
  whenever (.taps .self) (.mayDo .you
    (.chooseObjects .you .hand (.land &&& .owned) 1 1 >> .toBattlefield it)
    (.delayed (.begins .endStep .each)
      (Body.of (.chooseObjects .you .battlefield (.land &&& .yours) 1 1 >> .toHand it))) .skip)]
defcard 150 "Exploratory Mission" "{2}{R}{R}" "Enchantment" [
  landfall (.putCounters me quest 1 >> .turnOver .you (.cmp (.count (.only it .nonland)) .ge 1) (exile := true) >>
    .mayPlay (.only it .nonland) playIt .endOfTurn >>
    .whenC (quests 5) (.addMana (.exactly [.color .red, .color .red])))]
defcard 151 "Genesis Effect" "{4}{R}" "Instant" [
  spell (damageTo T 6 >> .destroy T2 >> make 1 newPlanet true) [tgt .creature, tgt (.land &&& .yours)]]
defcard 152 "Horta" "{4}{R}{R}" "Creature — Elemental" 7/6 [.trample, .cycling (mana! "{2}") .basicLand]
defcard 153 "Infinite Diversity" "{7}{R}{R}" "Sorcery" [
  spell (.exile T >> .copyCards T federation >> .castFree it anyNumber >> .exile me) [ECL.fromYard .instantOrSorcery]]
defcard 154 "Khaaaaaaaaaaaannn!" "{X}{R}" "Instant" [spell (damageTo T (2 * .x) >> exileIfItDies T) [tgt .creature]]
defcard 155 "Khan, Despot by Design" "{4}{R}" "Legendary Creature — Human Rogue" 5/4 [.trample,
  etb (.damage .self (some (field .enemy)) (some .opponents) 1)]
defcard 156 "La'An Noonien-Singh, Security" "{2}{R}{R}" "Legendary Creature — Human Soldier" 4/3 [
  attackInForce (gain T [.quality .cantBlock]) [tgt .creature]]
defcard 157 "Lwaxana Troi, Charming Guest" "{1}{R}" "Legendary Creature — Betazoid Advisor" 2/2 [selfHas [.quality .mayStayTapped],
  act [.mana (mana! "{2}"), .tap] (.modify T [.quality .triggersAgain] .whileSourceTapped) [tgt (.other &&& .mine)]]
defcard 158 "Munitions Enthusiast" "{1}{R}" "Creature — Klingon Warrior" 3/2 [.trample, dies (damageAny 1) [anyTarget]]
defcard 159 "The Naked Time" "{1}{R}" "Enchantment — Saga" [
  chapter [1] (.search .you (.basicLand &&& ECL.landType .mountain) 1 .battlefield (tapped := true)),
  chapter [2] (.delayed (.enters .mine) (Body.of (grow (.ref .event) >> gain (.ref .event) [.has .haste])) false .endOfTurn),
  chapter [3] (.sacrifice .you 1 .land)]
defcard 160 "Pah-Wraith" "{5}{R}{R}" "Creature — Wraith" 4/4 [.firstStrike, .haste,
  attacks (pump (field .mine) newWorlds 0)]
defcard 161 "Perils of the Past" "{1}{R}" "Instant" [
  spellModes [mode (pump T 3 2) [tgt .creature], mode (.destroy T) [tgt .artifact]]]
defcard 162 "Planetary Bombardment" "{R}" "Sorcery" [spell (damageTo T (.ite .creatureDiedThisTurn 4 2)) [tgt .creature]]
defcard 163 "Planetary Patrol" "{1}{R}" "Creature — Scout" 2/2 [landfall (pump me 1 1)]
defcard 164 "Plasma Cascade" "{2}{R}" "Instant" [spell (damageAny 3 >> ECL.rummage) [anyTarget]]
defcard 165 "Q, Stacking the Deck" "{2}{R}{R}" "Legendary Creature — Q" 4/4 [
  etb (.shuffle .you >> .turnOver .you (.cmp (.count (.only it .nonland)) .ge 1) (exile := true) >>
    .modify (.only it .nonland) [.addAbility (.activated {
      cost := [.exileFrom .hand 1 .any], zone := .exile, yourTurnOnly := true
      body := Body.of (.copyCards me 1 >> .castFree it 1 {}) })] .forever)]
defcard 166 "Quark, Humble Proprietor" "{2}{R}" "Legendary Creature — Ferengi Rogue" 1/2 [
  static (.player .you (.cantSacrifice (.token &&& .subtype (.artifact .treasure)))),
  whenever (.begins .upkeep .each) (make 1 treasure)]
defcard 167 "Ravenous Cosmozoan" "{5}{R}" "Creature — Fish" 3/3 [
  costsLess (countYard (.noncreature &&& .nonland)), .flying, .haste]
defcard 168 "Reckless Impulse" "{1}{R}" "Sorcery" [spell (impulse 2 .endOfYourNextTurn)]
defcard 169 "Red Alert!" "{2}{R}" "Instant" [
  costsLess 2 (.cmp (countField (.creature &&& .attackingPlayer .you)) .ge 1), spell (pump (field .mine) 2 0)]
defcard 170 "Sarcophagus, Ship of the Dead" "{2}{R}" "Legendary Artifact — Spacecraft" ([
  teamGets (.other &&& .mine) 1 0,
  whenever (.dies .creature) (.putCounters me charge 1) (cond := ~~~.isA .self .creature)] ++ ship 10 4 4)
defcard 171 "Savvy Profiteer" "{1}{R}" "Creature — Ferengi Rogue" 2/1 [tapFor [.color .red],
  act [.mana (mana! "{3}"), .tap] (make 1 treasure)]
defcard 172 "Silicate Surveyor" "{4}{R}" "Creature — Tholian Scout" 4/4 [.reach, etb (impulse 1 .endOfYourNextTurn)]
defcard 173 "Starfleet Security" "{R}" "Creature — Human Officer" 1/1 [.haste,
  whenever (.dies .self) (Act.investigate 1) (given := .yourTurn)]
defcard 174 "Tal Shiar Analyst" "{2}{R}" "Creature — Romulan Scientist" 3/2 [act [.tap] (damageEach .opponents 1),
  whenever (.casts .you .noncreature) (.untap me)]
defcard 175 "Targ Wrangler" "{2}{R}" "Creature — Klingon Warrior" 5/3 [.menace,
  atYour .endStep (.sacrifice .you 1 .nonland) (cond := .designated "attacked this turn")]
defcard 176 "Tasha Yar, Out of Time" "{1}{R}" "Legendary Creature — Human Officer" 2/1 [.haste,
  dies (impulse 1 .endOfYourNextTurn),
  .activated { cost := [.mana (mana! "{2}{R}"), .exileSelf], zone := .graveyard, sorcerySpeed := true
               body := Body.of (.createCopy .you 1 .self >> .note 0 >> sacrificeLater (.ref (.noted 0))) }]
defcard 177 "Test of Identity" "{1}{R}" "Instant" [
  spellModes [mode (pump T 1 1 [.has .doubleStrike]) [tgt (.tribe .klingon)],
    mode (.discard .you 1 >> .whenC (.cmp .thatMuch .ge 1) (.draw .you 2))]]
defcard 178 "Transporter Malfunction" "{1}{R}" "Sorcery" [spell (damageAny 3) [anyTarget], beamUp (mana! "{3}{R}{R}{R}")]
defcard 179 "Will Riker, First in the Field" "{3}{R}" "Legendary Creature — Human Officer" 4/3 [
  atYour .beginCombat (twoLands (tapped := false) >>
    .delayed (.begins .endStep .you) (Body.of (.sacrificeThose (.ref (.noted 1)))))]
defcard 180 "Worf, Intelligence Contractor" "{2}{R}" "Legendary Creature — Klingon Warrior Spy" 3/2 [
  etb (gain T [.control .you] >> .untap T >> gain T [.addSubtypes [.creature .warrior], .has .haste])
    [{ upTo (.countPlayers .opponents) (.enemy &&& .mvLE 3) with differentControllers := true }]]
defcard 181 "The Wrath of Khan" "{2}{R}" "Enchantment — Saga" [
  chapter [1] (damageTo T 4 >> .consider T >> .note 0 >> .delayed (.begins .beginCombat .each)
    (Body.of (gain (.ref (.noted 0)) [.control .you, .has .haste] >> .untap (.ref (.noted 0)))) true .endOfTurn) [tgt .enemy],
  chapter [2] (.mayPay .you [.exileFrom .hand 1 .any] (.draw .you 1) .skip),
  chapter [3] (.sacrifice .opponents 1 .nontoken)]

end MTG.Cards.TRK
