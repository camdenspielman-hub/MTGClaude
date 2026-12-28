import MTG.Cards.Registry
import MTG.Cards.TRK.Tokens

/-! # Star Trek: multicolored cards -/

namespace MTG.Cards.TRK
open Filter Ability

defcard 226 "All Good Things..." "{3}{G}{U}" "Enchantment — Saga" [
  chapter [1, 2, 3] (.draw .you 2 >> .chooseObjects .you .hand .owned 1 1 >> .exile it),
  chapter [4] (.whenC (.shareCardType (.all .exile (.exiledWith .self))) (.gainLife .you 10))]
defcard 227 "Borg Cube" "{5}{W}{B}" "Artifact — Spacecraft" ([.affinity (.artifact &&& .creature),
  whenever (.either (.enters .self) (.attacks .self))
    (.chooseObjects .you .exile (.creature &&& .exiledWith .self) 1 1 >>
      .ite (.cmp .thatMuch .ge 1) (Act.assimilateCard it) (.exile T)) [upTo 1 .creature]] ++
  ship 12 6 6 [teamHas machines [.has .flying]])
defcard 228 "The City on the Edge of Forever" "{3}{W}{B}" "Enchantment — Saga" [
  chapter [1] (.phaseOut (field (.artifact ||| .creature)) >> make 1 human01),
  chapter [2] (.draw .you 2 >> .loseLife .each 2),
  chapter [3] (.sacrifice .you 1 (.creature &&& .token) >> .whenC (.cmp .thatMuch .ge 1) (.gainLife .you 5))]
defcard 229 "Cleveland Booker, Empath" "{2}{R/G}{R/G}" "Legendary Creature — Kwejian Rogue" 2/2 [landfall (make 1 worm22),
  act [.mana (mana! "{8}")] (pump (field .mine) 2 0)]
defcard 230 "Constable Odo" "{3}{W/U}{W/U}" "Legendary Creature — Shapeshifter Detective" 4/3 [
  wheneverModes (.enters .self) [mode (stun T 2) [tgt .enemy], mode (Act.investigate 1 >> Act.investigate 1)]]
defcard 231 "Dal R'El, Augment Orphan" "{1}{R}{G}" "Legendary Creature — Human Mutant Rogue" 3/3 [
  landfall (.addMana (.oneOf [.color .red, .color .green])),
  act [.mana (mana! "{3}"), .sacrifice 1 .land] (.draw .you 1)]
defcard 232 "Daniels, Temporal Agent" "{2}{B/G}{B/G}" "Legendary Creature — Human Advisor" 3/1 [etb (.toHand T) [ECL.fromYard .creature],
  .activated { cost := [.mana (mana! "{2}"), .selfToLibrary .bottom], zone := .graveyard, body := Body.of (.gainLife .you 2) }]
defcard 233 "Dathon, His Heart Open" "{G}{U}{R}" "Legendary Creature — Tamarian Officer" 3/3 [
  whenever (.casts .you .enchantment)
    (.draw .you 1 >> .whenC (.isA .event (.subtype (.enchantment .saga))) (damageEach .opponents 2)),
  actSorcery [.mana (mana! "{2}")] (.anotherCounter T) [tgt (.enchantment &&& .yours)]]
defcard 234 "The Doctor, EMH" "{3}{G/W}{G/W}" "Legendary Artifact Creature — Illusion Doctor" 3/3 [
  etb (grow T >> grow (field (.mine &&& .anyCounter))) [tgt .creature]]
defcard 235 "The Duras Sisters" "{B/R}{B/R}" "Legendary Creature — Klingon Warrior" 3/2 [dies (make 1 klingon21)]
defcard 236 "D'Vana Tendi, Optimistic Ensign" "{1}{G/U}{G/U}" "Legendary Creature — Orion Scientist" 2/4 [
  act [.tap] (.untap T) [tgt .other], act [.mana (mana! "{3}")] (surveil 1)]
defcard 237 "Gowron, Eager for Battle" "{2}{B}{R}" "Legendary Creature — Klingon Warrior" 3/3 [
  whenever (.dies (.other &&& .creature)) (grow me),
  act [.sacrifice 1 (.other &&& .creature)] (gain me [.has .trample] >>
    .whenC (.isA .paid (.tribe .klingon)) (.draw .you 1 >> .loseLife .you 1))]
defcard 238 "Gray and Adira, Forever Joined" "{2}{U/R}{U/R}" "Legendary Creature — Trill Human Officer" 2/3 [
  atYour .beginCombat (.createCopy .you 1 (.target 0) [.removeSupertypes [.legendary]] >> .note 0 >>
      gain it [.has .haste] >> sacrificeLater (.ref (.noted 0)))
    [tgt .mine] (cond := .cmp (.happened (.casts .you .noncreature)) .ge 1)]
defcard 239 "Hemmer, Fixing What Is Broken" "{W}{U}" "Legendary Creature — Aenar Artificer" 2/3 [
  teamHas (spacecraft &&& .yours) [.has .hexproof] .yourTurn, whenever (.taps .self) loot]
defcard 240 "Hit It!" "{1}{R}{G}" "Enchantment" [teamHas .mine [.has .haste],
  etb (.reveal (.top .you 5) >> .note 0 >> .chooseObjects .you .library (.land &&& .is (.noted 0)) 1 1 >>
    .toBattlefield it (tapped := true) >> .toGraveyard leftover)]
defcard 241 "The Inner Light" "{3}{G}{W}" "Enchantment — Saga" [
  chapter [1] (.toBattlefield T) [ECL.fromYard (.creature &&& (.color .green ||| .color .white))],
  chapter [2] (.delayed (.dealsDamage (.is (.target 0)) none (some .each) (some true))
    (Body.of (.draw .you .eventAmount)) false .endOfTurn) [tgt .creature],
  chapter [3] (.gainLife .you (.greatest .power (field .mine)) >> make 1 treasure)]
defcard 242 "Kira Nerys, Firebrand" "{1}{R}{W}" "Legendary Creature — Bajoran Soldier" 4/3 [.trample,
  static (.replacement (.entersTapped .mine)) (youControl (.creature &&& .attacking)),
  static (.replacement (.entersAttacking .mine none)) (youControl (.creature &&& .attacking)),
  whenever (.enters (.other &&& .mine)) (pump (.ref .event) 1 1)]
defcard 243 "Kirk, Commanding Officer" "{1}{R}{W}" "Legendary Creature — Human Officer" 3/3 [
  attackInForce (impulse 1 .endOfTurn),
  act [.mana (mana! "{2}"), .sacrificeSelf] (.destroy T) [tgt (.artifact ||| .enchantment)]]
defcard 244 "Live Long and Prosper" "{5}{W}{U}" "Sorcery" [cantBeCountered,
  spell (.setLife .you (2 * .life .you) >> .draw .you (.count (.all .hand .owned)) >>
    .playerGets .you .noMaxHandSize .untilYourNextTurn)]
defcard 245 "Locutus, the One Who Speaks" "{W}{B}" "Legendary Artifact Creature — Borg" 1/1 [teamGets machines 1 1,
  .activated { cost := [.mana (mana! "{W}{B}"), .discardSelf], zone := .hand
               body := Body.of (damageTo T 2 >> .gainLife .you 2) [tgt .creature] }]
defcard 246 "Lore, Positronic Provocateur" "{1}{U/B}{U/B}" "Legendary Artifact Creature — Android Rogue" 2/3 [
  wheneverModes (.enters .self) [mode (pump T 1 0 [.quality .cantBeBlocked]) [tgt .creature], mode (surveil 2)]]
defcard 247 "L'Rell, Fierce Visionary" "{1}{B}{R}" "Legendary Creature — Klingon Warrior" 1/4 [atYour .beginCombat raider,
  act [.mana (mana! "{2}"), .sacrifice 1 (.other &&& (.creature ||| .artifact))] (surveil 1)]
defcard 248 "Mirror Universe Intrusion" "{1}{U}{B}" "Sorcery" [.kicker (mana! "{4}{U}{B}"),
  .spell { modal := true, altText := true
           modes := [{ mode (.createCopy .you 1 (.target 0) [.has .menace]) [tgt .enemy] with cond := ~~~.kicked },
             { mode (.consider (field (.creature &&& .controlledBy (.target 0))) >> .createCopy .you 1 .it [.has .menace])
                 [tgtOpponent] with cond := .kicked }] }]
defcard 249 "Nog, Ambitious Cadet" "{B}{G}" "Legendary Creature — Ferengi Rogue" 2/2 [.menace,
  act [.mana (mana! "{1}")] (.whenC (.isA .self (.tribe .rogue)) (.modify me
    [.setSubtypes [.creature .ferengi, .creature .scout], .setPT (some 3) (some 4),
      .addAbility (whenever (.taps .self) (surveil 2))] .forever)),
  act [.mana (mana! "{3}")] (.whenC (.isA .self (.tribe .scout)) (.modify me
    [.setSubtypes [.creature .ferengi, .creature .officer],
      .addAbility (static (.permission { zone := .graveyard, filter := .owned, lands := true, spells := false })),
      .addAbility (static (.player .you (.extraLands 1)))] .forever))]
defcard 250 "Phlox, Unorthodox Doctor" "{2}{G}{W}" "Legendary Creature — Denobulan Doctor" 3/4 [.trample,
  whenever (.dealsDamage (.mine &&& .anyCounter) none (some .each) (some true)) (.draw .you 1)]
defcard 251 "Sarek, Federation Ambassador" "{1}{G}{W}{U}" "Legendary Creature — Vulcan Advisor" 0/5 [
  atYour .beginCombat (.draw .you (.per 5 federation) >> .whenC (.cmp .thatMuch .ge 3) (grow (field .mine) 2))]
defcard 252 "Seven of Nine" "{2}{U}{B}" "Legendary Artifact Creature — Human Scientist" 2/4 [dilemma (.draw .you 1)]
defcard 253 "Spock, Always Your Friend" "{U}{R}" "Legendary Creature — Vulcan Human Scientist" 2/2 [
  etb (.dig 4 (.noncreature &&& .nonland) 1 (pos := .bottom))]
defcard 254 "The Traveler" "{G}{U}" "Legendary Creature — Scout" 0/3 [.reach, .vigilance,
  staticIn everywhere (.defines [.setPT (some newWorlds) none])]
defcard 255 "Vash, Freelance Archaeologist" "{1}{B}{G}" "Legendary Creature — Human Rogue Scientist" 2/4 [atYour .upkeep (surveil 1),
  whenever (.goes .owned (some .graveyard) none) (.draw .you 1) (perTurn := some 1)]
defcard 256 "Worf, Honor-Bound Warrior" "{R/W}{R/W}" "Legendary Creature — Klingon Warrior Officer" 1/1 [
  attackInForce (pump me (.stat .power .self) 0), actSorcery [.tapOthers 2 (.artifact ||| .creature)] (grow me)]
defcard 257 "Year of Hell" "{1}{U}{R}" "Enchantment — Saga" [
  chapter [1, 2, 3] (.draw .each 1 >> damageEach .each 2)]
defcard 258 "Zero, Incorporeal Sensate" "{1}{W/B}{W/B}" "Legendary Artifact Creature — Medusan Scientist" 2/2 [.lifelink,
  etb (lookAtHand >> .chooseObjects .you .hand (.nonland &&& .ownedBy (.target 0)) 0 1 >> .exile it >>
    .as (.target 0) (.mayPlay it { playIt with additional := [.mana (mana! "{2}")] } .forever)) [tgtOpponent]]

end MTG.Cards.TRK
