import MTG.Cards.Registry
import MTG.Cards.TMT.Tokens

/-! # Teenage Mutant Ninja Turtles: green cards -/

namespace MTG.Cards.TMT
open Filter Ability

defcard 112 "Courier of Comestibles" "{1}{G}" "Creature — Human Citizen" 1/2 [
  etb (.mayDo .you (.search .you aFood 1 .hand) (.whenC (.cmp .thatMuch .eq 0) (make 1 food)) (make 1 food))]
defcard 113 "Cowabunga!" "{G}" "Sorcery" [spell (.dig 4 (mutantNinjaTurtle ||| .land) 1)]
defcard 114 "Frog Butler" "{1}{G}" "Creature — Frog Spirit" 1/1 [.deathtouch, tapForAny,
  act [.mana (mana! "{2}")] (gain me [.has .reach])]
defcard 115 "Groundchuck & Dirtbag" "{4}{G}{G}" "Legendary Creature — Ox Mole Mutant" 8/8 [.trample,
  whenever (.tapsForMana .you .land) (.addMana (.exactly [.color .green]))]
defcard 116 "Guac & Marshmallow Pizza" "{G}" "Artifact — Food" [.flash,
  etb (pump T 2 2 >> .untap T) [tgt .creature], eatIt]
defcard 117 "Leatherhead, Swamp Stalker" "{2}{G}{G}" "Legendary Creature — Crocodile Mutant Rogue" 5/4 [.trample,
  entersWith 1 (.keyword .hexproof),
  hitsPlayer (.mayPay .you [ECL.removeCounter] (.whenYouDo (Body.of (.destroy T)
    [tgt ((.artifact ||| .enchantment) &&& .controlledBy .event)])) .skip)]
defcard 118 "Michelangelo, Game Master" "{2}{G}" "Legendary Creature — Mutant Ninja Turtle" 3/3 [disappear (grow me)]
defcard 119 "Michelangelo, Improviser" "{3}{G}" "Legendary Creature — Mutant Ninja Turtle" 4/4 [
  sneak (mana! "{2}{G}{G}"),
  hitsPlayer (.chooseObjects .you .hand (.owned &&& .creature) 0 1 >> .note 0 >>
    .chooseObjects .you .hand (.owned &&& .land &&& ~~~.is (.noted 0)) 0 1 >>
    .toBattlefield (.union it (.ref (.noted 0))))]
defcard 120 "Michelangelo, Mutant BFF" "{2}{G}{G}" "Legendary Creature — Mutant Ninja Turtle" 4/4 [
  teamHas (.mine &&& .anyCounter) [.quality (.cantBeBlockedByMoreThan 1)], entersOrAttacks (make 1 mutagen)]
defcard 121 "Michelangelo, Weirdness to 11" "{1}{G}" "Legendary Creature — Mutant Ninja Turtle" 1/1 [
  etb (make 1 mutagen), static (.replacement (.putCounters .mine (some .p1p1) (.plus 1)))]
defcard 122 "Michelangelo's Technique" "{4}{G}" "Sorcery" [sneak (mana! "{3}{G}"),
  spell (.lookAt (.top .you 8) >> .note 0 >>
    .chooseObjects .you .library (.is (.noted 0) &&& .creature &&& .mvLE 6) 0 1 >> .note 1 >>
    .chooseObjects .you .library (.is (.noted 0) &&& .creature &&& ~~~.is (.noted 1) &&&
      .mvLE (6 - .total .manaValue (.ref (.noted 1)))) 0 1 >>
    .toBattlefield (.union it (.ref (.noted 1))) >> .toLibrary (.all .library (.is (.noted 0))) .bottomRandom)]
defcard 123 "Mona Lisa, Science Geek" "{2}{G}" "Legendary Creature — Lizard Mutant" 1/3 [.reach,
  act [.tap] (.addMana (.anyOneColor (.stat .power .self)))]
defcard 124 "Mutagen Man, Living Ooze" "{X}{G}{G}" "Legendary Creature — Ooze Mutant" 2/3 [.trample,
  static (.abilityCost .each (.artifact &&& .token &&& .yours) none (.less 1)), etb (make .x mutagen)]
defcard 125 "Mutant Chain Reaction" "{2}{G}" "Sorcery" [
  spell (.destroy T >> make 1 mutagen) [upTo 1 (.artifact ||| .enchantment ||| .creature &&& .flying)]]
defcard 126 "New Generation's Technique" "{3}{G}" "Sorcery" [sneak (mana! "{2}{G}"),
  spell (.search .you .basicLand 2 .battlefield (tapped := true))]
defcard 127 "Novel Nunchaku" "{2}{G}" "Artifact — Equipment" [
  etb (.attach .self .target >> .whenC (.isA .attached (.is .target))
    (.whenYouDo (Body.of (.fight .attached .target) [upTo 1 .enemy]))) [tgt .mine],
  attachedGets 1 1 [.has .trample], .equip (mana! "{3}")]
defcard 128 "Party Dude" "{G}" "Enchantment — Class" ([etb (.create .each 1 food)] ++
  classLevel 2 [.mana (mana! "{1}{G}")] [whenever (.dies (.artifact &&& .theirs)) (.draw .you 1)] ++
  classLevel 3 [.mana (mana! "{4}{G}")] [whenever (.oneOrMore (.playerAttacksPlayer .each .opponents))
    (pump T (.count (.all .hand .owned)) (.count (.all .hand .owned))) [upTo 1 (.creature &&& .attacking)]])
defcard 129 "Primordial Pachyderm" "{3}{G}" "Creature — Elephant Avatar" 4/4 [.reach, .trample,
  etb (.gainLife .you 2)]
defcard 130 "Ragamuffin Raptor" "{4}{G}" "Creature — Dinosaur" 4/3 [
  etb (.toHand T) [ECL.fromYard (.creature ||| aFood) 0]]
defcard 131 "Rocksteady, Crash Courser" "{4}{G}{G}" "Legendary Creature — Rhino Mutant" 7/7 [
  selfHas [.quality (.cantBeBlockedByMoreThan 1)],
  teamHas (.tribe .boar &&& .yours) [.quality (.cantBeBlockedByMoreThan 1)],
  .cycling (mana! "{2}") (ECL.landType .forest)]
defcard 132 "Saved by the Shell" "{1}{G}" "Instant" [costsLess 1 (youControl (.tribe .turtle)),
  spell (grow T >> gain T [.has .trample, .has .hexproof, .has .indestructible]) [tgt .mine]]
defcard 133 "Tenderize" "{1}{G}" "Instant" [
  spell (.damage .target (some T2) none (.stat .power .target)) [tgt .mine, tgt .enemy]]
defcard 134 "Transdimensional Bovine" "{2}{G}" "Creature — Ox Avatar" 0/4 [.flying,
  act [.tap] (.addMana (.anyOneColor 2))]
defcard 135 "Turtle Power!" "{2}{G}" "Enchantment" [.flash, teamGets (.tribe .turtle &&& .yours) 2 2]
defcard 136 "Venus, Torn Between Worlds" "{4}{G}" "Legendary Creature — Mutant Frog Turtle" 5/5 [
  whenever (.isDealtDamage (some .self) none none) (grow me .eventAmount),
  whenever (.dealsDamage (.mine &&& .anyCounter) none (some .each) (some true))
    (.mayPay .you [.mana (mana! "{U}")] (.draw .you 1) .skip)]
defcard 137 "West Wind Avatar" "{5}{G}{G}" "Creature — Cat Spirit Avatar" 7/7 [.trample,
  entersOrAttacks (.mayDo .you (.sacrifice .you 1 (.token ||| .land)) (.gainLife .you 3) .skip), disappear (.draw .you 1)]
defcard 138 "Zoo Escapees" "{1}{G}" "Creature — Boar Rhino" 2/2 [whenever (.leaves .self) (make 1 mutagen)]

end MTG.Cards.TMT
