import MTG.Cards.ECL.Tokens

/-! # Lorwyn Eclipsed: green cards -/

namespace MTG.Cards.ECL

defcard 164 "Assert Perfection" "{1}{G}" "Sorcery" [
  spell (pump T 1 0 >> .damage .target (some T2) none (.stat .power .target)) [tgt .mine, upTo 1 .enemy]]
defcard 165 "Aurora Awakener" "{6}{G}" "Creature — Giant Druid" 7/7 [.trample,
  etb (.turnOver .you (.cmp (.count (.only it .permanentCard)) .ge vivid) >> .note 0 >>
    .chooseObjects .you .library (.is (.noted 0) &&& .permanentCard) 0 anyNumber >> .toBattlefield it >>
    .toLibrary (.all .library (.is (.noted 0))) .bottomRandom)]
defcard 166 "Bloom Tender" "{1}{G}" "Creature — Elf Druid" 1/1 [
  act [.tap] (.addMana (.eachColorAmong (field .yours)))]
defcard 167 "Blossoming Defense" "{G}" "Instant" [spell (pump T 2 2 [.has .hexproof]) [tgt .mine]]
defcard 168 "Bristlebane Battler" "{1}{G}" "Creature — Kithkin Soldier" 6/6 [.trample,
  .ward [.mana (mana! "{2}")], entersWith 5 .m1m1,
  whenever (.enters (.mine &&& .other)) (.removeCounters me .m1m1 1) (given := shrunken)]
defcard 169 "Bristlebane Outrider" "{3}{G}" "Creature — Kithkin Knight" 3/5 [
  selfHas [.quality (.cantBeBlockedBy (.powerLE 2))],
  selfGets 2 0 (cond := .cmp (.creaturesEntered .you true) .ge 1)]
defcard 170 "Celestial Reunion" "{X}{G}" "Sorcery" [
  staticIn [.stack] (.optionalCost "kin" [.beholdKin 2] false),
  spell (.find .you (.creature &&& .mvLE .x) 1 >> .reveal it >>
    .ite (.paid "kin" &&& .isA .it .chosenType) (.toBattlefield it) (.toHand it) >> .shuffle .you)]
defcard 171 "Champions of the Perfect" "{3}{G}" "Creature — Elf Warrior" 6/6 (champion .elf ++ [
  whenever (.casts .you .creature) (.draw .you 1)])
defcard 172 "Chomping Changeling" "{2}{G}" "Creature — Shapeshifter" 1/2 [changeling,
  etb (.destroy T) [upTo 1 (.artifact ||| .enchantment)]]
defcard 173 "Crossroads Watcher" "{2}{G}" "Creature — Kithkin Ranger" 3/3 [.trample,
  whenever (.enters (.mine &&& .other)) (pump me 1 0)]
defcard 174 "Dawn's Light Archer" "{2}{G}" "Creature — Elf Archer" 4/2 [.flash, .reach]
defcard 175 "Dundoolin Weaver" "{1}{G}" "Creature — Kithkin Druid" 2/1 [
  etb (.toHand T) [fromYard .permanentCard] (cond := youControl .creature 3)]
defcard 176 "Formidable Speaker" "{2}{G}" "Creature — Elf Druid" 2/4 [
  etb (.mayDo .you (.discard .you 1) (.search .you .creature 1 .hand) .skip),
  act [.mana (mana! "{1}"), .tap] (.untap T) [tgt .other]]
defcard 177 "Gilt-Leaf's Embrace" "{2}{G}" "Enchantment — Aura" [.flash, .enchant .creature,
  etb (gain (.ref .attached) [.has .trample, .has .indestructible]), attachedGets 2 0]
defcard 178 "Great Forest Druid" "{1}{G}" "Creature — Treefolk Druid" 0/4 [tapForAny]
defcard 179 "Luminollusk" "{3}{G}" "Creature — Elemental" 2/4 [.deathtouch, etb (.gainLife .you vivid)]
defcard 180 "Lys Alana Dignitary" "{1}{G}" "Creature — Elf Advisor" 2/3 [beholdOr .elf (mana! "{2}"),
  .activated { cost := [.tap], body := Body.of (.addMana (.exactly [.color .green, .color .green]))
               cond := .cmp (countYard (.tribe .elf)) .ge 1 }]
defcard 181 "Lys Alana Informant" "{1}{G}" "Creature — Elf Scout" 3/1 [
  whenever (.either (.enters .self) (.dies .self)) (surveil 1)]
defcard 182 "Midnight Tilling" "{1}{G}" "Instant" [
  spell (.mill .you 4 >> fromAmong .permanentCard (.toHand it))]
defcard 183 "Mistmeadow Council" "{4}{G}" "Creature — Kithkin Advisor" 4/3 [
  costsLess 1 (youControl (.tribe .kithkin)), etb (.draw .you 1)]
defcard 184 "Moon-Vigil Adherents" "{2}{G}{G}" "Creature — Elf Druid" 0/0 [.trample,
  selfGets (countField .mine + countYard .creature) (countField .mine + countYard .creature)]
defcard 185 "Morcant's Eyes" "{1}{G}" "Kindred Enchantment — Elf" [atYour .upkeep (surveil 1),
  actSorcery [.mana (mana! "{4}{G}{G}"), .sacrificeSelf] (make (countYard (.tribe .elf)) elf22)]
defcard 186 "Mutable Explorer" "{2}{G}" "Creature — Shapeshifter" 1/1 [changeling,
  etb (make 1 mutavault (tapped := true))]
defcard 187 "Pitiless Fists" "{3}{G}" "Enchantment — Aura" [.enchant .mine,
  etb (.fight .attached .target) [upTo 1 .enemy], attachedGets 2 2]
defcard 188 "Prismabasher" "{4}{G}{G}" "Creature — Elemental" 6/6 [.trample,
  etb (pump T vivid vivid) [upTo vivid .mine]]
defcard 189 "Prismatic Undercurrents" "{3}{G}" "Enchantment" [
  etb (.search .you .basicLand vivid .hand), static (.player .you (.extraLands 1))]
defcard 190 "Pummeler for Hire" "{4}{G}" "Creature — Giant Mercenary" 4/4 [.reach, .vigilance,
  .ward [.mana (mana! "{2}")],
  etb (.gainLife .you (.greatest .power (field (.tribe .giant &&& .yours))))]
defcard 191 "Safewright Cavalry" "{3}{G}" "Creature — Elf Warrior" 4/4 [
  selfHas [.quality (.cantBeBlockedByMoreThan 1)],
  act [.mana (mana! "{5}")] (pump T 2 2) [tgt (.tribe .elf &&& .yours)]]
defcard 192 "Sapling Nursery" "{6}{G}{G}" "Enchantment" [.affinity (landType .forest),
  landfall (make 1 treefolk34),
  act [.mana (mana! "{1}{G}"), .exileSelf]
    (gain (field (.yours &&& (.tribe .treefolk ||| landType .forest))) [.has .indestructible])]
defcard 193 "Selfless Safewright" "{3}{G}{G}" "Creature — Elf Warrior" 4/2 [.flash, convoke,
  etb (.chooseValue .creatureType >>
    gain (field (.yours &&& .other &&& .chosenType)) [.has .hexproof, .has .indestructible])]
defcard 194 "Shimmerwilds Growth" "{1}{G}" "Enchantment — Aura" [.enchant .land,
  static (.replacement (.asEnters .color)), attachedHas [.isChosenColor],
  whenever (.tapsForMana .each (.is .attached)) (.as (.controller .attached) (.addMana .chosenColor))]
defcard 195 "Spry and Mighty" "{4}{G}" "Sorcery" [
  spell (.whenC (youControl .creature 2) (.chooseObjects .you .battlefield .mine 2 2 >> .note 0 >>
    .noteNumber .self (.greatest .power it - .least .power it) >> .draw .you (.notedNumber .self) >>
    pump (.ref (.noted 0)) (.notedNumber .self) (.notedNumber .self) [.has .trample]))]
defcard 196 "Surly Farrier" "{1}{G}" "Creature — Kithkin Citizen" 2/2 [
  actSorcery [.tap] (pump T 1 1 [.has .vigilance]) [tgt .mine]]
defcard 197 "Tend the Sprigs" "{2}{G}" "Sorcery" [
  spell (.search .you .basicLand 1 .battlefield (tapped := true) >>
    .whenC (youControl (.land ||| .tribe .treefolk) 7) (make 1 treefolk34))]
defcard 198 "Thoughtweft Charge" "{1}{G}" "Instant" [
  spell (pump T 3 3 >> .whenC (.cmp (.creaturesEntered .you false) .ge 1) (.draw .you 1)) [tgt .creature]]
defcard 199 "Trystan, Callous Cultivator" "{2}{G}" "Legendary Creature — Elf Druid" 3/4 [.deathtouch,
    arrives (.mill .you 3 >> .whenC (.cmp (countYard (.tribe .elf)) .ge 1) (.gainLife .you 2)),
    turnsFor (mana! "{B}")]
  back "Trystan, Penitent Culler" "B" "Legendary Creature — Elf Warlock" 3/4 [.deathtouch,
    whenever (.transforms .self) (.mill .you 3 >>
      .mayDo .you (.chooseObjects .you .graveyard (.owned &&& .tribe .elf) 1 1 >> .exile it)
        (.loseLife .opponents 2) .skip),
    turnsFor (mana! "{G}")]
defcard 200 "Unforgiving Aim" "{2}{G}" "Instant" [
  spellModes [mode (.destroy T) [tgt (.creature &&& .flying)], mode (.destroy T) [tgt .enchantment],
    mode (make 1 elf22)]]
defcard 201 "Vinebred Brawler" "{2}{G}" "Creature — Elf Berserker" 4/2 [selfHas [.quality .mustBeBlocked],
  attacks (pump T 2 1) [tgt (.tribe .elf &&& .yours &&& .other)]]
defcard 202 "Virulent Emissary" "{G}" "Creature — Elf Assassin" 1/1 [.deathtouch,
  whenever (.enters (.mine &&& .other)) (.gainLife .you 1)]
defcard 203 "Wildvine Pummeler" "{6}{G}" "Creature — Giant Berserker" 6/5 [costsLess vivid, .reach, .trample]

end MTG.Cards.ECL
