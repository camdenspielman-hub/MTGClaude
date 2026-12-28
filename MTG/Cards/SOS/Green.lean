import MTG.Cards.Registry
import MTG.Cards.SOS.Tokens

/-! # Secrets of Strixhaven: green cards -/

namespace MTG.Cards.SOS
open Filter Ability
open ECL (fromYard)

defcard 138 "Aberrant Manawurm" "{3}{G}" "Creature — Wurm" 2/5 [.trample,
  whenever (.casts .you .instantOrSorcery) (pump me .eventAmount 0)]
defcard 139 "Additive Evolution" "{3}{G}{G}" "Enchantment" [etb (makeFractal 3),
  atYour .beginCombat (grow T >> gain T [.has .vigilance]) [tgt .mine]]
defcard 140 "Ambitious Augmenter" "{G}" "Creature — Turtle Wizard" 1/1 [.kw .increment,
  dies (make 1 fractal00 >> .putSameCounters it .event) (cond := hadCounters)]
defcard 141 "Burrog Barrage" "{1}{G}" "Instant" [
  spell (.whenC (.cmp (.thisTurn .instantsAndSorceriesCast .you) .gt (.ite (.isA .self (.wasCastBy .you)) 1 0))
      (pump T 1 0) >>
    .damage .target (some T2) none (.stat .power .target)) [tgt .mine, upTo 1 .enemy]]
defcard 142 "Chelonian Tackle" "{2}{G}" "Sorcery" [
  spell (pump T 0 10 >> .fight .target (.target 1)) [tgt .mine, upTo 1 .enemy]]
defcard 143 "Comforting Counsel" "{1}{G}" "Enchantment" [
  whenever (.gainsLife .you) (.putCounters me (.named "growth") 1),
  teamGets .mine 3 3 [] (.cmp (.counters (.named "growth") .self) .ge 5)]
defcard 144 "Efflorescence" "{2}{G}" "Instant" [
  spell (grow T 2 >> .whenC gained (gain T [.has .trample, .has .indestructible])) [tgt .creature]]
defcard 145 "Emeritus of Abundance" "{2}{G}" "Creature — Elf Druid" 3/4 [.vigilance, entersPrepared,
  attacks prepareMe (cond := youControl .land 8)]
  prepare "Regrowth" "{1}{G}" "Sorcery" [spell (.toHand T) [fromYard .any]]
defcard 146 "Emil, Vastlands Roamer" "{2}{G}" "Legendary Creature — Elf Druid" 3/3 [
  teamHas (.mine &&& .withP1P1) [.has .trample],
  act [.mana (mana! "{4}{G}"), .tap] (makeFractal (.differentNames (field (.land &&& .yours))))]
defcard 147 "Environmental Scientist" "{1}{G}" "Creature — Human Druid" 2/2 [
  etb (.may (.search .you .basicLand 1 .hand))]
defcard 148 "Follow the Lumarets" "{1}{G}" "Sorcery" [spell (.dig 4 (.creature ||| .land) (.ite gained 2 1))]
defcard 149 "Germination Practicum" "{3}{G}{G}" "Sorcery — Lesson" [spell (grow (field .mine) 2), .kw .paradigm]
defcard 150 "Glorious Decay" "{1}{G}" "Instant" [
  spellModes [mode (.destroy T) [tgt .artifact], mode (damageTo T 4) [tgt (.creature &&& .flying)],
    mode (.exile T >> .draw .you 1) [tgtIn .graveyard .any]]]
defcard 151 "Hungry Graffalon" "{3}{G}" "Creature — Giraffe" 3/4 [.reach, .kw .increment]
defcard 152 "Infirmary Healer" "{1}{G}" "Creature — Cat Cleric" 2/3 [entersPrepared]
  prepare "Stream of Life" "{X}{G}" "Sorcery" [spell (.gainLife .target .x) [tgtPlayer]]
defcard 153 "Lumaret's Favor" "{1}{G}" "Instant" [
  .triggered { event := .casts .you .self, zones := [.stack], body := Body.of (.whenC gained (.copySpell .self 1)) },
  spell (pump T 2 4) [tgt .creature]]
defcard 154 "Mindful Biomancer" "{1}{G}" "Creature — Dryad Druid" 2/2 [etb (.gainLife .you 1),
  .activated { cost := [.mana (mana! "{2}{G}")], body := Body.of (pump me 2 2), perTurn := some 1 }]
defcard 155 "Noxious Newt" "{1}{G}" "Creature — Salamander" 1/2 [.deathtouch, tapFor [.color .green]]
defcard 156 "Oracle's Restoration" "{G}" "Sorcery" [
  spell (pump T 1 1 >> .draw .you 1 >> .gainLife .you 1) [tgt .mine]]
defcard 157 "Pestbrood Sloth" "{3}{G}" "Creature — Plant Sloth" 4/4 [.reach, dies (make 2 pest11)]
defcard 158 "Planar Engineering" "{3}{G}" "Sorcery" [
  spell (.sacrifice .you 2 .land >> .search .you .basicLand 4 .battlefield (tapped := true))]
defcard 159 "Shopkeeper's Bane" "{2}{G}" "Creature — Badger Pest" 4/2 [.trample, attacks (.gainLife .you 2)]
defcard 160 "Slumbering Trudge" "{X}{G}" "Creature — Plant Beast" 6/6 [
  entersWith (3 - .x) .stun, entersTapped (.cmp .x .le 2)]
defcard 161 "Snarl Song" "{5}{G}" "Sorcery" [
  spell (make 2 fractal00 >> grow it .colorsSpent >> .gainLife .you .colorsSpent)]
defcard 162 "Studious First-Year" "{G}" "Creature — Bear Wizard" 1/1 [entersPrepared]
  prepare "Rampant Growth" "{1}{G}" "Sorcery" [spell (.search .you .basicLand 1 .battlefield (tapped := true))]
defcard 163 "Tenured Concocter" "{4}{G}" "Creature — Troll Druid" 4/5 [.vigilance,
  whenever (.becomesTarget .self .opponents) (.may (.draw .you 1)), selfGets 2 0 [] gained]
defcard 164 "Thornfist Striker" "{2}{G}" "Creature — Elf Druid" 3/3 [.ward [.mana (mana! "{1}")],
  teamGets .mine 1 0 [.has .trample] gained]
defcard 165 "Topiary Lecturer" "{2}{G}" "Creature — Elf Druid" 1/2 [.kw .increment,
  act [.tap] (.addMana (.many (.stat .power .self) (.color .green)))]
defcard 166 "Vastlands Scavenger" "{1}{G}{G}" "Creature — Bear Druid" 4/4 [.deathtouch, entersPrepared]
  prepare "Bind to Life" "{4}{G}" "Instant" [spell (.mill .you 7 >> .oneOf (.only it .creature) >> .toBattlefield it)]
defcard 167 "Wild Hypothesis" "{X}{G}" "Sorcery" [spell (makeFractal .x >> surveil 2)]
defcard 168 "Wildgrowth Archaic" "{2/G}{2/G}" "Creature — Avatar" 0/0 [.reach, .trample, entersWith .colorsSpent,
  whenever (.casts .you .creature)
    (.shield (.ref .event) (.entersWithCounters .self .p1p1 (.colorsSpentOn .event)) .forever)]
defcard 169 "Zimone's Experiment" "{3}{G}" "Sorcery" [
  spell (.lookAt (.top .you 5) >> .note 0 >>
    .chooseObjects .you .library (.is (.noted 0) &&& (.creature ||| .land)) 0 2 >> .reveal it >> .note 1 >>
    .toLibrary (.all .library (.is (.noted 0) &&& ~~~(.is (.noted 1)))) .bottomRandom >>
    .toBattlefield (.only (.ref (.noted 1)) .land) (tapped := true) >> .toHand (.only (.ref (.noted 1)) .nonland))]

end MTG.Cards.SOS
