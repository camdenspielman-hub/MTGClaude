import MTG.Cards.FDN.Gold
import MTG.Cards.HOB.Tokens

/-! # The Hobbit: colorless cards and lands -/

namespace MTG.Cards.HOB
open Filter Ability
open ECL (alsoPay landType)

defcard 1 "Long-Bodied Grey Dog" "{3}" "Creature — Dog" 2/2 [.flash, .reach, etb (make 1 treasure (tapped := true))]
defcard 2 "Old Thrush" "{2}" "Creature — Bird" 1/2 [.flying, etb (.gainLife .you 2 >> .may (.searchToTop .basicLand))]
-- a single card goes onto the battlefield
defcard 3 "Troop of Ponies" "{2}" "Creature — Horse" 2/1 [
  act [.mana (mana! "{2}"), .tap, .sacrificeSelf] (.find .you .basicLand 2 >> .note 0 >> .oneOf (.ref (.noted 0)) >>
    .toBattlefield it (tapped := true) >> .toHand (.all .library (.is (.noted 0))) >> .shuffle .you)]
defcard 170 "The Arkenstone" "{5}" "Legendary Artifact" [teamGets .mine 1 1, atYour .endStep (.draw .you 1)]
  adventure "Seek the Heart" "{2}{W}" "Sorcery — Adventure" [spell (.search .you (.creature &&& .legendary) 1 .hand)]
defcard 171 "The Black Arrow" "{3}" "Legendary Artifact — Equipment" [.flash,
  etb (damageAny 1 >> .whenC (.cmp .thatMuch .ge 1 &&& .isA .target (.tribe .dragon)) (.destroy T)) [anyTarget],
  attachedGets 1 1 [.has .reach], .equip (mana! "{1}")]
defcard 172 "Dwarven Mattock" "{2}" "Artifact — Equipment" [etb (.attach .self .target) [tgt (.tribe .dwarf &&& .yours)],
  attachedGets 2 2 [.addAbility (.ward [.mana (mana! "{1}")])], .equip (mana! "{3}")]
defcard 173 "Giant's Boulder" "{1}" "Artifact" [etb (.scry 2),
  act [.mana (mana! "{1}"), .tap] (.addMana (.anyOneColor 1)),
  act [.mana (mana! "{7}"), .tap, .sacrificeSelf] (.destroy T) [tgt .any]]
defcard 174 "Glamdring, Foe-hammer" "{2}" "Legendary Artifact — Equipment" [
  static (.spellCost .you .instantOrSorcery (.less (.stat .power .attached))), .equip (mana! "{2}")]
  adventure "Gleam of Death" "{3}{U}" "Sorcery — Adventure" [spell (.mill .you 6 >> .toHand (.only it .instantOrSorcery))]
defcard 175 "Key to the Side-Door" "{1}" "Artifact" [
  act [.mana (mana! "{2}"), .tap] (gain T [.quality .cantBeBlocked]) [tgt .creature],
  act [.mana (mana! "{1}"), .tap, .discard 1 (.legendary &&& .sameNameAsAny (field (.legendary &&& .yours)))]
    (.draw .you 2)]
defcard 176 "My Precious" "{3}" "Legendary Artifact — Equipment" [attachedHas [.has .hexproof, .quality .cantBeBlocked],
  .kwCost .equip [.mana (mana! "{2}"), .life 2]]
  adventure "Allure of Power" "{1}{B}" "Instant — Adventure" [alsoPay (.sacrifice 1 .creature), spell (.draw .you 2)]
defcard 177 "Orcrist, Goblin-cleaver" "{3}" "Legendary Artifact — Equipment" [attachedGets 2 2 [.has .trample],
  whenever (.dealsDamage (.is .attached) none (some .each) (some true))
    (.chooseValue .creatureType >> make (countField (.mine &&& .chosenType)) treasure), .equip (mana! "{3}")]
defcard 178 "Sting, Bilbo's Sword" "{2}" "Legendary Artifact — Equipment" [.flash,
  etb (.putCounters me .hone (countField (.creature &&& .controlledBy .target)) >> .attach .self (.target 1))
    [tgtOpponent, upTo 1 .mine], .equip (mana! "{3}")]
defcard 179 "Thrór's Map" "{2}" "Legendary Artifact" [etb (.search .you .basicLand 1 .hand),
  act [.mana (mana! "{2}"), .tap] loot]
defcard 180 "Well-Worn Spatula" "{1}" "Artifact — Equipment" [etb (.gainLife .you 2), attachedGets 1 1, .equip (mana! "{1}")]
defcard 181 "Elven Passage" "" "Land" [act [.tap, .life 1, .sacrificeSelf]
  (.search .you .basicLand 1 .battlefield (tapped := true) >> .note 0 >>
    .mayPay .you [.behold (.tribe .elf)] (.untap (.ref (.noted 0))) .skip)]
defcard 182 "Elvenking's Halls" "" "Land" (homeland [.green, .blue] (mana! "{2}{G}{U}") (.tribe .elf))
defcard 183 "Goblin-town" "" "Land" (homeland [.black, .red] (mana! "{2}{B}{R}") (.tribe .goblin ||| .tribe .orc))
defcard 184 "Hobbit Hole" "" "Land" [act [.tap, .sacrificeSelf] (.search .you .basicLand 1 .battlefield (tapped := true)),
  .cycling (mana! "{4}") (.tribe .halfling)]
defcard 185 "Iron Hills" "" "Land" (homeland [.red, .white] (mana! "{2}{R}{W}") (.tribe .dwarf))
defcard 186 "Lake-town" "" "Land" (homeland [.white, .blue] (mana! "{2}{W}{U}") (.tribe .human))
defcard 187 "The Lonely Mountain" "" "Land — Mountain" [entersTapped (~~~youControl equipment),
  static (.abilityCost .each .self none (.less (countField (equipment &&& .yours)))),
  actSorcery [.mana (mana! "{4}{R}"), .tap] (make 1 dwarf22)]
defcard 188 "Mirkwood" "" "Land"
  (homeland [.black, .green] (mana! "{2}{B}{G}") (.tribe .bear ||| .tribe .spider ||| .tribe .wolf))
reprint 189 "Plains"
reprint 190 "Island"
reprint 191 "Swamp"
reprint 192 "Mountain"
reprint 193 "Forest"

end MTG.Cards.HOB
