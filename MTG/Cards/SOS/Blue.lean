import MTG.Cards.FDN.Blue
import MTG.Cards.FDN.ExtraWUB
import MTG.Cards.SOS.Tokens

/-! # Secrets of Strixhaven: blue cards -/

namespace MTG.Cards.SOS
open Filter Ability
open ECL (fromYard)

def increment : Ability := .kw .increment

defcard 38 "Banishing Betrayal" "{1}{U}" "Instant" [spell (.toHand T >> surveil 1) [tgt .nonland]]
defcard 39 "Brush Off" "{2}{U}{U}" "Instant" [
  staticIn [.stack] (.selfCost (.lessMana (mana! "{1}{U}"))) (.isA .self (.targeting (.spell &&& .instantOrSorcery))),
  spell (.counterSpell T) [tgtSpell]]
defcard 40 "Campus Composer" "{3}{U}" "Creature — Merfolk Bard" 3/4 [ward2, entersPrepared]
  prepare "Aqueous Aria" "{4}{U}" "Sorcery" [spell (make 1 elemental33)]
defcard 41 "Chase Inspiration" "{U}" "Instant" [spell (pump T 0 3 [.has .hexproof]) [tgt .mine]]
defcard 42 "Deluge Virtuoso" "{2}{U}" "Creature — Human Wizard" 2/2 [
  etb (.tap T >> .putCounters T .stun 1) [tgt .enemy], opus (.ite fiveSpent (pump me 2 2) (pump me 1 1))]
defcard 43 "Divergent Equation" "{X}{X}{U}" "Instant" [
  spell (.toHand T >> .exile me) [tgtIn .graveyard (.owned &&& .instantOrSorcery) 0 .x]]
defcard 44 "Echocasting Symposium" "{4}{U}{U}" "Sorcery — Lesson" [
  spell (.createCopy .target 1 (.target 1)) [tgtPlayer, tgt .mine], .kw .paradigm]
defcard 45 "Emeritus of Ideation" "{3}{U}{U}" "Creature — Human Wizard" 5/5 [.flying, ward2, entersPrepared,
  attacks (.mayPay .you [.exileFrom .graveyard 8 .any] prepareMe .skip)]
  prepare "Ancestral Recall" "{U}" "Instant" [spell (.draw .target 3) [tgtPlayer]]
defcard 46 "Encouraging Aviator" "{2}{U}" "Creature — Bird Wizard" 2/3 [.flying, attacks prepareMe]
  prepare "Jump" "{U}" "Instant" [spell (gain T [.has .flying]) [tgt .creature]]
reprint 47 "Essence Scatter"
defcard 48 "Exhibition Tidecaller" "{U}" "Creature — Djinn Wizard" 0/2 [
  opus (.mill .target (.ite fiveSpent 10 3)) [tgtPlayer]]
defcard 49 "Flow State" "{1}{U}" "Sorcery" [
  spell (lookTake 3 (.ite (.cmp (countYard .instant) .ge 1 &&& .cmp (countYard .sorcery) .ge 1) 2 1)
    (.toLibrary it .bottom))]
defcard 50 "Fractal Anomaly" "{U}" "Instant" [spell (makeFractal (.thisTurn .cardsDrawn .you))]
defcard 51 "Fractalize" "{X}{U}" "Instant" [
  spell (.modify T [.setColors [.green, .blue], .setSubtypes [.creature .fractal],
    .setPT (some (.x + 1)) (some (.x + 1))] .endOfTurn) [tgt .creature]]
defcard 52 "Harmonized Trio" "{U}" "Creature — Merfolk Bard Wizard" 1/1 [act [.tap, .tapOthers 2 .creature] prepareMe]
  prepare "Brainstorm" "{U}" "Instant" [
    spell (.draw .you 3 >> .chooseObjects .you .hand .owned 2 2 >> .toLibrary it .top)]
defcard 53 "Homesickness" "{4}{U}{U}" "Instant" [
  spell (.draw .target 2 >> .tap T2 >> .putCounters T2 .stun 1) [tgtPlayer, upTo 2 .creature]]
defcard 54 "Hydro-Channeler" "{1}{U}" "Creature — Merfolk Wizard" 1/3 [
  act [.tap] (.addMana (.exactly [.color .blue]) forSpells),
  act [.mana (mana! "{1}"), .tap] (.addMana (.anyOneColor 1) forSpells)]
defcard 55 "Jadzi, Steward of Fate" "{2}{U}" "Legendary Creature — Human Wizard" 2/4 [entersPrepared,
  etb (.draw .you 2 >> .discard .you 2)]
  prepare "Oracle's Gift" "{X}{X}{U}" "Sorcery" [
    spell (make .x fractal00 >> grow (field (.tribe .fractal &&& .yours)) .x)]
defcard 56 "Landscape Painter" "{1}{U}" "Creature — Merfolk Wizard" 2/1 [entersPrepared]
  prepare "Vibrant Idea" "{4}{U}" "Sorcery" [spell (.draw .you 2)]
defcard 57 "Mana Sculpt" "{1}{U}{U}" "Instant" [
  spell (.counterSpell T >> .whenC (youControl (.tribe .wizard)) (.noteNumber .self (.manaSpentOn .target) >>
    .delayed (.either (.begins .main1 .you) (.begins .main2 .you))
      (Body.of (.addMana (.many (.notedNumber .self) .colorless))))) [tgtSpell]]
defcard 58 "Mathemagics" "{X}{X}{U}{U}" "Sorcery" [
  spell (.noteNumber .self 1 >> .times .x (.noteNumber .self (2 * .notedNumber .self)) >>
    .draw .target (.notedNumber .self)) [tgtPlayer]]
defcard 59 "Matterbending Mage" "{2}{U}" "Creature — Human Wizard" 2/2 [
  etb (.toHand T) [upTo 1 (.creature &&& .other)],
  whenever (.casts .you .hasX) (gain me [.quality .cantBeBlocked])]
defcard 60 "Muse Seeker" "{1}{U}" "Creature — Elf Wizard" 1/2 [
  opus (.draw .you 1 >> .whenC (~~~fiveSpent) (.discard .you 1))]
defcard 61 "Muse's Encouragement" "{4}{U}" "Instant" [spell (make 1 elemental33 >> surveil 2)]
defcard 62 "Orysa, Tide Choreographer" "{4}{U}" "Legendary Creature — Merfolk Bard" 2/2 [
  costsLess 3 (.cmp (.total .toughness (field .mine)) .ge 10), etb (.draw .you 2)]
defcard 63 "Pensive Professor" "{1}{U}{U}" "Creature — Human Wizard" 0/2 [increment,
  whenever (.countersPut .each (some .p1p1) .self) (.draw .you 1)]
defcard 64 "Procrastinate" "{X}{U}" "Sorcery" [spell (.tap T >> .putCounters T .stun (2 * .x)) [tgt .creature]]
reprint 65 "Quick Study"
defcard 66 "Run Behind" "{3}{U}" "Instant" [
  costsLess 1 (.isA .self (.targeting (.creature &&& .attacking))), spell (.toLibrary T .ownersChoice) [tgt .creature]]
defcard 67 "Skycoach Conductor" "{2}{U}" "Creature — Bird Pilot" 2/3 [.flash, .flying, .vigilance, entersPrepared]
  prepare "All Aboard" "{U}" "Instant" [spell (.exile T >> .toBattlefield it) [tgt (.mine &&& ~~~(.tribe .pilot))]]
defcard 68 "Spellbook Seeker" "{3}{U}" "Creature — Bird Wizard" 3/3 [.flying, entersPrepared]
  prepare "Careful Study" "{U}" "Sorcery" [spell (.draw .you 2 >> .discard .you 2)]
defcard 69 "Tester of the Tangential" "{1}{U}" "Creature — Djinn Wizard" 1/1 [increment,
  atYour .beginCombat (.mayPay .you [.mana (mana! "{X}")]
    (.whenYouDo (Body.of (.moveCounters .self .target (some .p1p1) .x) [tgt (.creature &&& .other)])) .skip)]
defcard 70 "Textbook Tabulator" "{2}{U}" "Creature — Frog Wizard" 0/3 [increment, etb (surveil 2)]
defcard 71 "Wisdom of Ages" "{4}{U}{U}{U}" "Sorcery" [
  spell (.toHand (.all .graveyard (.owned &&& .instantOrSorcery)) >> .playerGets .you .noMaxHandSize .forever >>
    .exile me)]

end MTG.Cards.SOS
