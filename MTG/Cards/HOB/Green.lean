import MTG.Cards.Registry
import MTG.Cards.HOB.Tokens

/-! # The Hobbit: green cards -/

namespace MTG.Cards.HOB
open Filter Ability
open ECL (landType)

defcard 116 "Attercop" "{1}{G}" "Creature — Spider" 2/1 [.reach, .deathtouch, landfall (pump me 1 1)]
defcard 117 "Bejeweled Warg" "{1}{G}" "Creature — Wolf" 3/2 [.trample,
  wheneverModes (.dealsDamage .self none (some .each) (some true))
    [mode (grow T) [tgt (.tribe .wolf &&& .yours)], mode (make 1 treasure)]]
defcard 118 "Beorn, Reluctant Host" "{4}{G}" "Legendary Creature — Human Bear Shapeshifter" 5/5 [.trample]
  adventure "Till and Tend" "{1}{G}" "Sorcery — Adventure" [spell (.playerGets .you (.extraLands 1) .endOfTurn)]
defcard 119 "Beorn the Fierce" "{3}{G}{G}" "Legendary Creature — Bear Shapeshifter Warrior" 6/6 [.trample,
  teamGets (.tribe .bear &&& .yours &&& .other) 2 2,
  atYour .beginCombat (.putCounters T (.keyword .trample) 1 >> .modify T [.addSubtypes [.creature .bear]] .forever >>
    .whenC (youControl (.tribe .bear) 3) (.draw .you 2)) [upTo 1 .mine]]
defcard 120 "Beorn's Hospitality" "{1}{G}" "Enchantment" [landfall (grow T) [tgt .mine],
  act [.mana (mana! "{5}{G}{G}")] (
    let n := countField (.land &&& .yours)
    .modify me [.addTypes [.creature], .addSubtypes [.creature .bear],
      .addAbility (static (.modifySelf [.setPT (some n) (some n)]))] .forever)]
defcard 121 "Boughside Wanderers" "{4}{G}{G}" "Creature — Elf Scout" 4/4 [etb (.dig 4 .permanentCard 1),
  landfall (pump me 2 2)]
defcard 122 "Cantankerous Keepers" "{5}{G}" "Creature — Elf Soldier" 4/3 [.affinity (.tribe .elf),
  etb (.mill .you 4 >> .toHand (.only it (.tribe .elf)))]
defcard 123 "Dancing from Dark to Dawn" "{3}{G}{G}" "Enchantment" [
  whenever (.casts .you .creature) (grow T (.stat .manaValue .event)) [tgt .mine], landfall (make 1 bear22)]
defcard 124 "Down in the Valley" "{2}{G}" "Enchantment — Saga" [chapter [1] (.search .you .basicLand 1 .hand),
  chapter [2] (.modify me [.addAbility (landfall (make 1 elf11))] .forever),
  chapter [3, 4] (pump (field (.tribe .elf &&& .yours)) 1 0 [.has .vigilance])]
defcard 125 "Galion, Elvenking's Butler" "{2}{G}{G}" "Legendary Creature — Elf Advisor" 4/4 [
  attacks (gain T [.setPT (some (.stat .power .self)) (some (.stat .toughness .self))]) [upTo 1 (.mine &&& .other)]]
defcard 126 "Gigantic Big Bear" "{5}{G}{G}" "Creature — Bear" 10/7 [cantBeCountered, .hexproof, .haste]
defcard 127 "Guardian of the Halls" "{1}{G}" "Creature — Elf Soldier" 2/2 [.trample,
  act [.mana (mana! "{5}{G}{G}")] (grow me 3)]
defcard 128 "Little Bear" "{2}{G}" "Creature — Bear" 3/2 [.flash,
  etb (.untap T >> .whenC (.isA .target (.tribe .bear)) (grow T)) [tgt (.mine &&& .other)]]
defcard 129 "Mirkwood Pathmaker" "{2}{G}" "Creature — Elf Ranger" 0/0 [
  let n := countField (.land &&& .yours)
  staticIn everywhere (.defines [.setPT (some n) (some n)])]
defcard 130 "Nasty Little Rabbit" "{G}" "Creature — Rabbit" 1/2 [atYour .beginCombat (grow me) (cond := ferocious)]
defcard 131 "The Notary Hobbits" "{3}{G}{G}" "Legendary Creature — Halfling Advisor" 1/1 [
  etb (.createCopy .you 2 .self [.removeSupertypes [.legendary]]) (cond := .isA .self .nontoken),
  act [.tap] (.addMana (.many (countField (.tribe .halfling &&& .yours)) .colorless))]
defcard 132 "Old Fat Spider" "{4}{G}{G}" "Creature — Spider" 6/7 [.reach,
  selfHas [.quality (.cantBeBlockedBy (.creature &&& .powerLE 2))],
  whenever (.becomesTarget .self .opponents) (.draw .you 1)]
defcard 133 "Ordinary Bear" "{3}{G}" "Creature — Bear" 4/5
defcard 134 "Part in Friendship" "{4}{G}" "Enchantment" [
  whenever (.dies (.mine &&& .nontoken)) (.turnOver .you (.cmp (.count (.only it .creature)) .ge 1) >> .note 0 >>
    .consider (.only it .creature) >>
    .ite (.isA .it (.mvLE (countField (.land &&& .yours)))) (.toBattlefield it) (.toHand it) >>
    .toLibrary (.all .library (.is (.noted 0))) .bottomRandom) (perTurn := some 1)]
defcard 135 "Quarrel" "{1}{G}" "Instant" [
  spell (.damage .target (some T2) none (.stat .power .target)) [tgt .mine, tgt .enemy]]
defcard 136 "Radagast of Rhosgobel" "{2}{G}{G}" "Legendary Creature — Avatar Wizard" 2/5 [
  static (.spellCost .you .creature (.less 2)) (.cmp (.happened (.casts .you .creature)) .eq 0),
  static (.player .you (.flashFor .creature)) (.cmp (.happened (.casts .you .creature)) .eq 0)]
defcard 137 "Through the Forest Gate" "{6}{G}{G}" "Sorcery" [
  spell (.dig 20 .land anyNumber .battlefield (tapped := true) >> .shuffle .you >> .gainLife .you 8)]
defcard 138 "Troll Negotiations" "{2}{G}{G}" "Sorcery" [spell (grow T 2 >> .fight .target (.target 1)) [tgt .mine, tgt .enemy]]
defcard 139 "Warg Tactics" "{1}{G}" "Instant" [spellModes [mode (.destroy T) [tgt (.creature &&& .flying)],
  mode (grow T >> gain T [.has .trample, .has .hexproof]) [tgt .mine]]]
defcard 140 "Wargling" "{1}{G}" "Creature — Wolf" 2/2 [
  attacks (pump me 1 0 >> gain (field .mine) [.has .trample]) (given := ferocious)]
defcard 141 "Wilderland Scrounger" "{4}{G}" "Creature — Wolf" 3/6 [attacks (grow (field .mine)) (given := ferocious)]
defcard 142 "Wood Elves" "{2}{G}" "Creature — Elf Scout" 1/1 [etb (.search .you (landType .forest) 1 .battlefield)]
defcard 143 "Woodland Weavemaster" "{1}{G}" "Creature — Elf Druid" 1/2 [.vigilance,
  whenever (.enters (.tribe .elf &&& .yours &&& .other)) (pump me 1 1),
  act [.tap] (.addMana (.anyOneColor (.stat .power .self))
    { onlyCast := some (.tribe .elf), orActivate := some (.tribe .elf) })]

end MTG.Cards.HOB
