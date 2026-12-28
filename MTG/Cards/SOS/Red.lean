import MTG.Cards.FDN.ExtraRG
import MTG.Cards.SOS.Tokens

/-! # Secrets of Strixhaven: red cards -/

namespace MTG.Cards.SOS
open Filter Ability
open ECL (fromYard rummage)

defcard 106 "Ancestral Anger" "{R}" "Sorcery" [
  spell (pump T (1 + countYard (.named "Ancestral Anger")) 0 [.has .trample] >> .draw .you 1) [tgt .creature]]
defcard 107 "Archaic's Agony" "{4}{R}" "Sorcery" [
  spell (damageTo T .colorsSpent >> exilePlayable .excess) [tgt .creature]]
defcard 108 "Artistic Process" "{3}{R}{R}" "Sorcery" [
  spellModes [mode (damageTo T 6) [tgt .creature], mode (damageTo (field (.creature &&& ~~~.yours)) 2),
    mode (make 1 elemental33 >> gain it [.has .haste])]]
defcard 109 "Blazing Firesinger" "{2}{R}" "Creature — Dwarf Bard" 2/3 [entersPrepared]
  prepare "Seething Song" "{2}{R}" "Instant" [spell (.addMana (.many 5 (.color .red)))]
defcard 110 "Charging Strifeknight" "{2}{R}" "Creature — Spirit Knight" 3/3 [.haste,
  act [.tap, .discard 1 .any] (.draw .you 1)]
defcard 111 "Choreographed Sparks" "{R}{R}" "Instant" [
  staticIn [.stack] (.modifySelf [.quality .cantBeCopied]),
  spellModes [mode (.copySpell .target 1) [tgtSpell (.instantOrSorcery &&& .yours)],
    mode (.copySpell .target 1 >> .modify it [.has .haste,
      .addAbility (whenever (.begins .endStep .each) (.sacrificeThose me))] .forever)
      [tgtSpell (.creature &&& .yours)]] 1 2]
defcard 112 "Duel Tactics" "{R}" "Sorcery" [
  spell (damageTo T 1 >> gain T [.quality .cantBlock]) [tgt .creature], .flashback [.mana (mana! "{1}{R}")]]
defcard 113 "Emeritus of Conflict" "{1}{R}" "Creature — Human Wizard" 2/2 [.firstStrike,
  whenever (.casts .you .any) prepareMe (given := .cmp (.thisTurn .spellsCast .you) .eq 3)]
  prepare "Lightning Bolt" "{R}" "Instant" [spell (damageAny 3) [anyTarget]]
defcard 114 "Expressive Firedancer" "{1}{R}" "Creature — Human Sorcerer" 2/2 [
  opus (pump me 1 1 >> .whenC fiveSpent (gain me [.has .doubleStrike]))]
defcard 115 "Flashback" "{R}" "Instant" [spell (gain T [.flashbackForManaCost]) [fromYard .instantOrSorcery]]
defcard 116 "Garrison Excavator" "{3}{R}" "Creature — Orc Sorcerer" 3/4 [.menace, whenever yardShrinks (make 1 spirit22)]
defcard 117 "Goblin Glasswright" "{1}{R}" "Creature — Goblin Sorcerer" 2/2 [entersPrepared]
  prepare "Craft with Pride" "{R}" "Sorcery" [spell (make 1 treasure)]
defcard 118 "Heated Argument" "{4}{R}" "Instant" [
  spell (damageTo T 6 >> .may (.chooseObjects .you .graveyard .owned 1 1 >> .exile it)
    (.damage .self none (some (.controller .target)) 2)) [tgt .creature]]
defcard 119 "Impractical Joke" "{R}" "Sorcery" [
  spell (.rule (.cantPrevent .any) .endOfTurn >> damageTo T 3) [upTo 1 (.creature ||| .planeswalker)]]
defcard 120 "Improvisation Capstone" "{5}{R}{R}" "Sorcery — Lesson" [
  spell (.turnOver .you (.cmp (.total .manaValue it) .ge 4) (exile := true) >> .castFree it anyNumber), .kw .paradigm]
defcard 121 "Living History" "{1}{R}" "Enchantment" [etb (make 1 spirit22),
  whenever (.playerAttacks .you .creature 1) (pump T 2 0) [tgt (.creature &&& .attacking)] (cond := yardShrank)]
defcard 122 "Maelstrom Artisan" "{1}{R}{R}" "Creature — Minotaur Sorcerer" 3/2 [.haste, entersPrepared]
  prepare "Rocket Volley" "{1}{R}" "Sorcery" [spell (.destroy T) [tgt (.land &&& ~~~(.supertype .basic))]]
defcard 123 "Magmablood Archaic" "{2/R}{2/R}{2/R}" "Creature — Avatar" 2/2 [.reach, .trample, entersWith .colorsSpent,
  whenever (.casts .you .instantOrSorcery) (pump (field .mine) (.colorsSpentOn .event) 0)]
defcard 124 "Mica, Reader of Ruins" "{3}{R}" "Legendary Creature — Human Artificer" 4/4 [.ward [.life 3],
  whenever (.casts .you .instantOrSorcery) (.mayPay .you [.sacrifice 1 .artifact] (.copySpell .event 1) .skip)]
defcard 125 "Molten-Core Maestro" "{1}{R}" "Creature — Goblin Bard" 2/2 [.menace,
  opus (grow me >> .whenC fiveSpent (.addMana (.many (.stat .power .self) (.color .red))))]
defcard 126 "Pigment Wrangler" "{4}{R}" "Creature — Orc Sorcerer" 4/4 [.flying, entersPrepared]
  prepare "Striking Palette" "{R}" "Sorcery" [
    spell (.delayed (.casts .you .instantOrSorcery) (Body.of (.copySpell .event 1)) true .endOfTurn)]
defcard 127 "Rearing Embermare" "{4}{R}" "Creature — Horse Beast" 4/5 [.reach, .haste]
defcard 128 "Rubble Rouser" "{2}{R}" "Creature — Dwarf Sorcerer" 1/4 [etb rummage,
  act [.tap, .exileFrom .graveyard 1 .any]
    (.addMana (.exactly [.color .red]) >> .whenYouDo (Body.of (damageEach .opponents 1)))]
reprint 129 "Seize the Spoils"
defcard 130 "Steal the Show" "{2}{R}" "Sorcery" [
  spellModes [mode (discardAnyThenDraw .target) [tgtPlayer],
    mode (damageTo T (countYard .instantOrSorcery)) [tgt (.creature ||| .planeswalker)]] 1 2]
defcard 131 "Strife Scholar" "{2}{R}" "Creature — Orc Sorcerer" 3/2 [.ward [.life 2], entersPrepared]
  prepare "Awaken the Ages" "{5}{R}" "Sorcery" [spell (make 2 spirit22)]
defcard 132 "Tablet of Discovery" "{2}{R}" "Artifact" [
  etb millPlayable,
  tapFor [.color .red], act [.tap] (.addMana (.exactly [.color .red, .color .red]) forSpells)]
defcard 133 "Tackle Artist" "{3}{R}" "Creature — Orc Sorcerer" 4/3 [.trample, opus (grow me (.ite fiveSpent 2 1))]
defcard 134 "Thunderdrum Soloist" "{1}{R}" "Creature — Dwarf Bard" 1/3 [.reach,
  opus (damageEach .opponents (.ite fiveSpent 3 1))]
defcard 135 "Tome Blast" "{1}{R}" "Sorcery" [spell (damageAny 2) [anyTarget], .flashback [.mana (mana! "{4}{R}")]]
defcard 136 "Unsubtle Mockery" "{2}{R}" "Instant" [spell (damageTo T 4 >> surveil 1) [tgt .creature]]
defcard 137 "Zealous Lorecaster" "{5}{R}" "Creature — Giant Sorcerer" 4/4 [etb (.toHand T) [fromYard .instantOrSorcery]]

end MTG.Cards.SOS
