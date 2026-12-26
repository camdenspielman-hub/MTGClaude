import MTG.Cards.FDN.Tokens

/-! # Foundations: green (main set) -/

namespace MTG.Cards.FDN

defcard 98 "Ambush Wolf" "{2}{G}" "Creature — Wolf" 4/2 [.flash,
  etb (.exile T) [tgtIn .graveyard .any 0 1]]
defcard 99 "Apothecary Stomper" "{4}{G}{G}" "Creature — Elephant" 4/4 [.vigilance,
  wheneverModes (.enters .self) [mode (grow T 2) [tgt .mine], mode (.gainLife .you 4)]]
defcard 100 "Beast-Kin Ranger" "{2}{G}" "Creature — Elf Ranger" 3/3 [.trample,
  whenever (.enters (.mine &&& .other)) (pump me 1 0)]
defcard 101 "Cackling Prowler" "{3}{G}" "Creature — Hyena Rogue" 4/3 [.ward [.mana (mana! "{2}")],
  atYour .endStep (grow me) (cond := .creatureDiedThisTurn)]
defcard 102 "Eager Trufflesnout" "{2}{G}" "Creature — Boar" 4/2 [.trample, hitsPlayer (make 1 food)]
defcard 103 "Elfsworn Giant" "{3}{G}{G}" "Creature — Giant" 5/3 [.reach, landfall (make 1 elfWarrior11)]
defcard 104 "Elvish Regrower" "{2}{G}{G}" "Creature — Elf Druid" 4/3 [
  etb (.toHand T) [tgtIn .graveyard (.permanentCard &&& .owned)]]
defcard 105 "Felling Blow" "{2}{G}" "Sorcery" [
  spell (grow T >> .damage (.target 0) (some T2) none (.stat .power (.target 0)))
    [tgt .mine, tgt .enemy]]
defcard 106 "Loot, Exuberant Explorer" "{2}{G}" "Legendary Creature — Beast Noble" 1/4 [
  static (.player .you (.extraLands 1)),
  act [.mana (mana! "{4}{G}{G}"), .tap]
    (.dig 6 (.creature &&& .mvLE (countField (.land &&& .yours))) 1 .battlefield)]
defcard 107 "Mossborn Hydra" "{2}{G}" "Creature — Elemental Hydra" 0/0 [.trample, entersWith 1,
  landfall (.doubleCounters me (some .p1p1))]
defcard 108 "Needletooth Pack" "{3}{G}{G}" "Creature — Dinosaur" 4/5 [
  atYour .endStep (grow T 2) [tgt .mine] .creatureDiedThisTurn]
defcard 109 "Preposterous Proportions" "{5}{G}{G}" "Sorcery" [
  spell (pump (field .mine) 10 10 [.has .vigilance])]
defcard 110 "Quakestrider Ceratops" "{3}{G}{G}{G}" "Creature — Dinosaur" 12/8
defcard 111 "Quilled Greatwurm" "{4}{G}{G}" "Creature — Wurm" 7/7 [.trample,
  whenever (.dealsDamage .mine (some .any) (some .each) (some true))
    (grow (.ref .eventSource) .eventAmount) (given := .yourTurn),
  staticIn [.graveyard] (.permission { zone := .graveyard
                                       additional := [.removeCountersAmong 6 .mine] })]
defcard 112 "Spinner of Souls" "{2}{G}" "Creature — Spider Spirit" 4/3 [.reach,
  whenever (.dies (.mine &&& .nontoken &&& .other)) (.may (.revealUntil .you .creature .hand .library))]
defcard 113 "Sylvan Scavenging" "{1}{G}{G}" "Enchantment" [
  wheneverModes (.begins .endStep .you) [mode (grow T) [tgt .mine],
    mode (.whenC (youControl (.creature &&& .powerGE 4)) (make 1 raccoon33))]]
defcard 114 "Treetop Snarespinner" "{3}{G}" "Creature — Spider" 1/4 [.reach, .deathtouch,
  actSorcery [.mana (mana! "{2}{G}")] (grow T) [tgt .mine]]
defcard 211 "Affectionate Indrik" "{5}{G}" "Creature — Beast" 4/4 [
  etb (.may (.fight .self (.target 0))) [tgt (.creature &&& ~~~.yours)]]
defcard 212 "Bite Down" "{1}{G}" "Instant" [
  spell (.damage (.target 0) (some T2) none (.stat .power (.target 0)))
    [tgt .mine, tgt ((.creature ||| .planeswalker) &&& ~~~.yours)]]
defcard 213 "Blanchwood Armor" "{2}{G}" "Enchantment — Aura" [.enchant .creature,
  let n := countField (.subtype (.land .forest) &&& .yours)
  attachedGets n n]
defcard 214 "Broken Wings" "{2}{G}" "Instant" [
  spell (.destroy T) [tgt (.artifact ||| .enchantment ||| .creature &&& .flying)]]
defcard 215 "Bushwhack" "{G}" "Sorcery" [
  spellModes [mode (.search .you .basicLand 1 .hand),
    mode (.fight (.target 0) (.target 1)) [tgt .mine, tgt (.creature &&& ~~~.yours)]]]
defcard 216 "Doubling Season" "{4}{G}" "Enchantment" [
  static (.replacement (.createTokens .you (.times 2))),
  static (.replacement (.putCounters .yours none (.times 2)))]
defcard 217 "Dwynen, Gilt-Leaf Daen" "{2}{G}{G}" "Legendary Creature — Elf Warrior" 3/4 [.reach,
  teamGets (.mine &&& .tribe .elf &&& .other) 1 1,
  attacks (.gainLife .you (countField (.tribe .elf &&& .yours &&& .attacking)))]
defcard 218 "Dwynen's Elite" "{1}{G}" "Creature — Elf Warrior" 2/2 [
  etb (make 1 elfWarrior11) (cond := youControl (.tribe .elf &&& .other))]
defcard 219 "Elvish Archdruid" "{1}{G}{G}" "Creature — Elf Druid" 2/2 [
  teamGets (.mine &&& .tribe .elf &&& .other) 1 1,
  act [.tap] (.addMana (.many (countField (.tribe .elf &&& .yours)) (.color .green)))]
defcard 220 "Garruk's Uprising" "{2}{G}" "Enchantment" [
  etb (.draw .you 1) (cond := youControl (.creature &&& .powerGE 4)),
  teamHas .mine [.has .trample],
  whenever (.enters (.mine &&& .powerGE 4)) (.draw .you 1)]
defcard 221 "Genesis Wave" "{X}{G}{G}{G}" "Sorcery" [
  spell (.dig .x (.permanentCard &&& .mvLE .x) anyNumber .battlefield .graveyard (reveal := true))]
defcard 222 "Ghalta, Primal Hunger" "{10}{G}{G}" "Legendary Creature — Elder Dinosaur" 12/12 [
  costsLess (.total .power (field .mine)), .trample]
defcard 223 "Giant Growth" "{G}" "Instant" [spell (pump T 3 3) [tgt .creature]]
defcard 224 "Gnarlid Colony" "{1}{G}" "Creature — Beast" 2/2 [.kicker (mana! "{2}{G}"),
  entersWith 2 (cond := .kicked), teamHas (.mine &&& .withP1P1) [.has .trample]]
defcard 225 "Grow from the Ashes" "{2}{G}" "Sorcery" [.kicker (mana! "{2}"),
  spell (.search .you .basicLand (.ite .kicked 2 1) .battlefield)]
defcard 226 "Inspiring Call" "{2}{G}" "Instant" [
  spell (.consider (field (.mine &&& .withP1P1)) >> .note 0 >> .draw .you .thatMuch >>
    gain (.ref (.noted 0)) [.has .indestructible])]
defcard 227 "Llanowar Elves" "{G}" "Creature — Elf Druid" 1/1 [tapFor [.color .green]]
defcard 228 "Mild-Mannered Librarian" "{G}" "Creature — Human" 1/1 [
  .activated { cost := [.mana (mana! "{3}{G}")], once := true
               body := Body.of (.modify me [.setSubtypes [.creature .werewolf]] .forever >>
                 grow me 2 >> .draw .you 1) }]
defcard 229 "Nessian Hornbeetle" "{1}{G}" "Creature — Insect" 2/2 [
  atYour .beginCombat (grow me) (cond := youControl (.creature &&& .other &&& .powerGE 4))]
defcard 230 "Overrun" "{2}{G}{G}{G}" "Sorcery" [spell (pump (field .mine) 3 3 [.has .trample])]
defcard 231 "Reclamation Sage" "{2}{G}" "Creature — Elf Shaman" 2/1 [
  etb (.may (.destroy T)) [tgt (.artifact ||| .enchantment)]]
defcard 232 "Scavenging Ooze" "{1}{G}" "Creature — Ooze" 2/2 [
  act [.mana (mana! "{G}")]
    (.exile T >> .whenC (.isA (.target 0) .creature) (grow me >> .gainLife .you 1))
    [tgtIn .graveyard .any]]
defcard 233 "Snakeskin Veil" "{G}" "Instant" [spell (grow T >> gain T [.has .hexproof]) [tgt .mine]]
defcard 234 "Vivien Reid" "{3}{G}{G}" "Legendary Planeswalker — Vivien" loyalty 5 [
  loyalty 1 (.dig 4 (.creature ||| .land) 1),
  loyalty (-3) (.destroy T) [tgt (.artifact ||| .enchantment ||| .creature &&& .flying)],
  loyalty (-8) (.emblem .you
    [teamGets .mine 2 2 [.has .vigilance, .has .trample, .has .indestructible]])]
defcard 235 "Wary Thespian" "{1}{G}" "Creature — Cat Druid" 3/1 [
  whenever (.either (.enters .self) (.dies .self)) (.surveil 1)]
defcard 236 "Wildwood Scourge" "{X}{G}" "Creature — Hydra" 0/0 [entersWith .x,
  whenever (.countersPut .each (some .p1p1) (.mine &&& .other &&& ~~~(.tribe .hydra))) (grow me)]

end MTG.Cards.FDN
