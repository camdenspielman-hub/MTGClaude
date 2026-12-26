import MTG.Cards.FDN.Tokens

/-! # Foundations: blue (main set) -/

namespace MTG.Cards

defcard 29 "Arcane Epiphany" "{3}{U}{U}" "Instant" [
  costsLess 1 (youControl (.tribe .wizard)), spell (.draw .you 3)]
defcard 30 "Archmage of Runes" "{3}{U}{U}" "Creature — Giant Wizard" 3/6 [
  static (.spellCost .you .instantOrSorcery (.less 1)),
  whenever (.casts .you .instantOrSorcery) (.draw .you 1)]
defcard 31 "Bigfin Bouncer" "{3}{U}" "Creature — Shark Pirate" 3/2 [etb (.toHand T) [tgt .enemy]]
defcard 32 "Cephalid Inkmage" "{2}{U}" "Creature — Octopus Wizard" 2/2 [
  etb (.surveil 3), selfHas [.quality .cantBeBlocked] threshold]
defcard 33 "Clinquant Skymage" "{3}{U}" "Creature — Bird Wizard" 1/1 [.flying,
  whenever (.draws .you) (grow me)]
defcard 34 "Curator of Destinies" "{4}{U}{U}" "Creature — Sphinx" 5/5 [cantBeCountered, .flying,
  etb (.piles 5)]
defcard 35 "Drake Hatcher" "{1}{U}" "Creature — Human Wizard" 1/3 [.vigilance, .prowess,
  hitsPlayer (.putCounters me (.named "incubation") .eventAmount),
  act [.removeCounters (.named "incubation") 3] (make 1 drake22)]
defcard 36 "Elementalist Adept" "{1}{U}" "Creature — Human Wizard" 2/1 [.flash, .prowess]
defcard 37 "Erudite Wizard" "{2}{U}" "Creature — Human Wizard" 2/3 [
  whenever (.draws .you) (grow me) (given := secondDraw)]
defcard 38 "Faebloom Trick" "{2}{U}" "Instant" [
  spell (make 2 faerie11 >> .whenYouDo (Body.of (.tap T) [tgt .enemy]))]
defcard 39 "Grappling Kraken" "{4}{U}{U}" "Creature — Kraken" 5/6 [
  landfall (.tap T >> .putCounters T .stun 1) [tgt .enemy]]
defcard 40 "High Fae Trickster" "{3}{U}" "Creature — Faerie Wizard" 4/2 [.flash, .flying,
  static (.player .you (.flashFor .any))]
defcard 41 "Homunculus Horde" "{3}{U}" "Creature — Homunculus" 2/2 [
  whenever (.draws .you) (.createCopy .you 1 .self) (given := secondDraw)]
defcard 42 "Icewind Elemental" "{4}{U}" "Creature — Elemental" 3/4 [.flying, etb loot]
defcard 43 "Inspiration from Beyond" "{2}{U}" "Sorcery" [
  spell (.mill .you 3 >> .chooseObjects .you .graveyard (.owned &&& .instantOrSorcery) 1 1 >>
    .toHand it),
  .flashback [.mana (mana! "{5}{U}{U}")]]
defcard 44 "Kaito, Cunning Infiltrator" "{1}{U}{U}" "Legendary Planeswalker — Kaito" loyalty 3 [
  whenever (.dealsDamage .mine none (some .each) (some true)) (.putCounters me .loyalty 1),
  loyalty 1 (gain T [.quality .cantBeBlocked] >> loot) [upTo 1 .mine],
  loyalty (-2) (make 1 ninja21),
  loyalty (-9) (.emblem .you [whenever (.casts .each .any) (make 1 ninja21)])]
defcard 45 "Kiora, the Rising Tide" "{2}{U}" "Legendary Creature — Merfolk Noble" 3/2 [
  etb (.draw .you 2 >> .discard .you 2),
  attacks (.may (make 1 scionOfTheDeep)) (cond := threshold)]
defcard 46 "Lunar Insight" "{2}{U}" "Sorcery" [
  spell (.draw .you (.differentManaValues (field (.nonland &&& .yours))))]
defcard 47 "Mischievous Mystic" "{1}{U}" "Creature — Human Wizard" 2/1 [.flying,
  whenever (.draws .you) (make 1 faerie11) (given := secondDraw)]
defcard 48 "Refute" "{1}{U}{U}" "Instant" [spell (.counterSpell T >> loot) [tgtSpell]]
defcard 49 "Rune-Sealed Wall" "{2}{U}" "Artifact Creature — Wall" 0/6 [.defender,
  act [.tap] (.surveil 1)]
defcard 50 "Skyship Buccaneer" "{3}{U}{U}" "Creature — Human Pirate" 4/3 [.flying,
  etb (.draw .you 1) (cond := .youAttackedThisTurn)]
defcard 51 "Sphinx of Forgotten Lore" "{2}{U}{U}" "Creature — Sphinx" 3/3 [.flash, .flying,
  attacks (gain T [.flashbackForManaCost]) [tgtIn .graveyard (.instantOrSorcery &&& .owned)]]
defcard 52 "Strix Lookout" "{1}{U}" "Creature — Bird" 1/2 [.flying, .vigilance,
  act [.mana (mana! "{1}{U}"), .tap] loot]
defcard 53 "Uncharted Voyage" "{3}{U}" "Instant" [
  spell (.toLibrary T .ownersChoice >> .surveil 1) [tgt .creature]]
defcard 150 "Aegis Turtle" "{U}" "Creature — Turtle" 0/5
defcard 151 "Aetherize" "{3}{U}" "Instant" [spell (.toHand (field (.creature &&& .attacking)))]
defcard 152 "Brineborn Cutthroat" "{1}{U}" "Creature — Merfolk Pirate" 2/1 [.flash,
  whenever (.casts .you .any) (grow me) (given := ~~~.yourTurn)]
defcard 153 "Essence Scatter" "{1}{U}" "Instant" [spell (.counterSpell T) [tgtSpell .creature]]
defcard 154 "Extravagant Replication" "{4}{U}{U}" "Enchantment" [
  atYour .upkeep (.createCopy .you 1 (.target 0)) [tgt (.nonland &&& .yours &&& .other)]]
defcard 155 "Fleeting Distraction" "{U}" "Instant" [
  spell (pump T (-1) 0 >> .draw .you 1) [tgt .creature]]
defcard 156 "Imprisoned in the Moon" "{2}{U}" "Enchantment — Aura" [
  .enchant (.creature ||| .land ||| .planeswalker),
  attachedHas [.setTypes [.land], .setSubtypes [], .setColors [], .loseAllAbilities,
    .addAbility (tapFor [.colorless])]]
defcard 157 "Lightshell Duo" "{3}{U}" "Creature — Rat Otter" 3/4 [.prowess, etb (.surveil 2)]
defcard 158 "Micromancer" "{3}{U}" "Creature — Human Wizard" 3/3 [
  etb (.may (.search .you (.instantOrSorcery &&& .stat .manaValue .eq 1) 1 .hand))]
defcard 159 "Mocking Sprite" "{2}{U}" "Creature — Faerie Rogue" 2/1 [.flying,
  static (.spellCost .you .instantOrSorcery (.less 1))]
defcard 160 "An Offer You Can't Refuse" "{U}" "Instant" [
  spell (.counterSpell T >> .create (.controller (.target 0)) 2 treasure) [tgtSpell .noncreature]]
defcard 161 "Omniscience" "{7}{U}{U}{U}" "Enchantment" [
  static (.permission { filter := .owned, cost := .free })]
defcard 162 "Run Away Together" "{1}{U}" "Instant" [
  spell (.toHand T) [{ tgt .creature 2 2 with differentControllers := true }]]
defcard 163 "Self-Reflection" "{4}{U}{U}" "Sorcery" [
  spell (.createCopy .you 1 (.target 0)) [tgt .mine], .flashback [.mana (mana! "{3}{U}")]]
defcard 164 "Spectral Sailor" "{U}" "Creature — Spirit Pirate" 1/1 [.flash, .flying,
  act [.mana (mana! "{3}{U}")] (.draw .you 1)]
defcard 165 "Think Twice" "{1}{U}" "Instant" [
  spell (.draw .you 1), .flashback [.mana (mana! "{2}{U}")]]
defcard 166 "Time Stop" "{4}{U}{U}" "Instant" [spell .endTheTurn]
defcard 167 "Tolarian Terror" "{6}{U}" "Creature — Serpent" 5/5 [
  costsLess (countYard .instantOrSorcery), .ward [.mana (mana! "{2}")]]
defcard 168 "Witness Protection" "{U}" "Enchantment — Aura" [.enchant .creature,
  attachedHas [.name "Legitimate Businessperson", .setTypes [.creature],
    .setSubtypes [.creature .citizen], .setColors [.green, .white], .loseAllAbilities, .setPT (some 1) (some 1)]]

end MTG.Cards
