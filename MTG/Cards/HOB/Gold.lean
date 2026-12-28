import MTG.Cards.Registry
import MTG.Cards.HOB.Tokens

/-! # The Hobbit: multicolored cards -/

namespace MTG.Cards.HOB
open Filter Ability

defcard 144 "Bard, King of Dale" "{4}{W}{U}" "Legendary Creature — Human Noble Archer" 3/5 [.reach, .vigilance,
  static (.replacement (.draw .you (.times 2)))
    (~~~(.yourTurn &&& .step .draw &&& .cmp (.thisTurn .drawnThisStep .you) .eq 0)),
  static (.replacement (.createTokens .you (.times 2)))]
defcard 145 "Bard the Bowman" "{1}{W}{U}" "Legendary Creature — Human Archer" 1/3 [.reach,
  whenever (.draws .you) (grow T >> gain T [.has .lifelink]) [tgt .creature] (given := secondDraw)]
defcard 146 "Bard's Company" "{2}{W}{U}" "Creature — Human Citizen" 2/3 [
  staticIn everywhere (.player .you (.flashFor .self)) (youControl (.tribe .human)),
  teamGets (.mine &&& .other) 1 1, whenever arrivesOrAttacks Act.recruit]
defcard 147 "Bifur, Melodic Rider" "{4}{R/W}{R/W}" "Legendary Creature — Dwarf Bard" 4/5 [storied,
  whenever arrivesOrAttacks (grow T) [tgt .creature], static (.extraTrigger none (.tribe .dwarf &&& .yours)) story]
defcard 148 "Bolg of the North" "{3}{B}{R}" "Legendary Creature — Goblin Soldier" 5/5 [
  etb (.mayDo .you (.sacrifice .you 1 (.creature &&& .other)) (.noteNumber .self (.stat .power .it) >>
    .whenYouDo (Body.of (damageTo T (.notedNumber .self) >> .whenC (.cmp .excess .ge 1) (goblins .excess))
      [tgt (.creature &&& .other)])) .skip)]
defcard 149 "Bolg's Company" "{B}{R}" "Creature — Goblin Soldier" 2/2 [
  selfHas [.has .haste] (youControl (.tribe .goblin &&& .other)),
  act [.tap, .sacrifice 1 (.tribe .goblin &&& .other)] (.addMana (.exactly [.color .black, .color .red]))]
defcard 150 "The Chief Warg" "{2}{B}{G}" "Legendary Creature — Wolf" 3/3 [.menace,
  whenever youAttack (.draw .you 1 >> .loseLife .you 1) (given := ferocious)]
defcard 151 "Chief Warg's Company" "{1}{B}{G}" "Creature — Wolf" 5/3 [.trample,
  selfHas [.quality .cantAttack] (~~~youControl (.tribe .wolf &&& .other) 2), atYour .upkeep (make 1 wolf22)]
defcard 152 "Dáin's Company" "{R}{W}" "Creature — Dwarf Warrior" 2/2 [
  selfHas [.has .lifelink] (youControl (.tribe .dwarf &&& .other)), etb (.dig 4 (.tribe .dwarf ||| equipment) 1)]
defcard 153 "Duskwatch Hunter" "{2}{B/G}" "Creature — Wolf" 3/1 [selfHas [.quality (.cantBeBlockedBy .token)],
  etb (grow T) [tgt .creature]]
defcard 154 "Dwalin, Weaponmaster" "{1}{R/W}" "Legendary Creature — Dwarf Warrior" 2/1 [.firstStrike,
  whenever arrivesOrAttacks (.putCounters (field (equipment &&& .yours)) .hone 1)]
defcard 155 "Eagle's Rescue" "{2}{W/U}{W/U}" "Enchantment — Aura" [.enchant .creature,
  attachedGets 2 2 [.has .flying],
  .activated { cost := [.mana (mana! "{2}{W/U}{W/U}")], zone := .graveyard, sorcerySpeed := true
               body := Body.of (.putOnto me { attachedTo := some .target }) [tgt (.mine &&& .powerLE 1)] }]
defcard 156 "Fearsome Goblin Pair" "{2}{B/R}" "Creature — Goblin Soldier" 1/1 [dies (goblins 4)]
defcard 157 "Goblin Plate Mail" "{1}{B/R}" "Artifact — Equipment" [etb (goblins 1 >> .attach .self .it),
  attachedGets 1 0 [.has .menace], .equip (mana! "{4}")]
defcard 158 "The Great Goblin" "{1}{B/R}{B/R}" "Legendary Creature — Goblin Noble" 3/2 [
  let horde : Filter := (.tribe .goblin ||| .tribe .orc ||| .tribe .army) &&& .yours
  whenever (.countersPut .you none horde) (damageEach .target 2) [tgtOpponent],
  let horde : Filter := (.tribe .goblin ||| .tribe .orc ||| .tribe .army) &&& .yours
  whenever (.dies (horde &&& .other)) exileAndPlay]
defcard 159 "Large Bear" "{3}{B/G}{B/G}" "Creature — Bear" 5/5 [.reach, .trample, .haste]
defcard 160 "Mirkwood Nurturer" "{2}{G/U}" "Creature — Elf Ranger" 3/2 [
  etb (.toHand T >> .whenC (.cmp .thatMuch .ge 1) (grow me)) [upTo 1 (.yours &&& .other)]]
defcard 161 "Nori, Teller of Tales" "{1}{R/W}" "Legendary Creature — Dwarf Bard" 2/2 [
  attacks (gain T [.has .firstStrike]) [tgt (.creature &&& .attacking)]]
defcard 162 "Patient Instructor" "{2}{W/U}" "Creature — Human Citizen" 2/2 [.vigilance, etb Act.recruit]
defcard 163 "Silvan Reveler" "{2}{G}{U}" "Creature — Elf Citizen" 3/2 [
  etb (loot >> .toBattlefield (.all .graveyard (.is .it &&& .land)) (tapped := true)),
  .triggered { event := .enters (.land &&& .yours), zones := [.graveyard]
               body := Body.of (.mayPay .you [.mana (mana! "{1}{G}{U}")] (.toHand me) .skip) }]
defcard 164 "Smaug, Wicked Worm" "{3}{B}{R}" "Legendary Creature — Dragon" 5/5 [.flying,
  etb (make (countField (.artifact &&& .theirs)) treasure (tapped := true)),
  whenever (.casts .you .any) (.draw .you 1 >> .loseLife .you 1)
    (cond := .isA .event (.paidWithManaFrom (.subtype (.artifact .treasure))))]
defcard 165 "Thorin Oakenshield" "{R}{W}" "Legendary Creature — Dwarf Noble" 3/2 [.trample, storied,
  teamHas ((.artifact ||| .creature) &&& .yours) [.addAbility (.ward [.mana (mana! "{1}")])] story]
defcard 166 "Thranduil, Sindarin Liege" "{2}{G/U}{G/U}" "Legendary Creature — Elf Noble" 2/3 [
  teamGets (.tribe .elf &&& .yours &&& .other) 1 1, landfall (make 1 elf11)]
  adventure "Silvan Rally" "{1}{G/U}{G/U}" "Sorcery — Adventure" [spell (.mill .you 4 >> .note 0 >>
    .may (.oneOf (.only (.ref (.noted 0)) .land) >> .note 1) >>
    .may (.oneOf (.only (.ref (.noted 0)) (.land &&& ~~~.is (.noted 1))) >> .note 2) >>
    .toHand (.union (.ref (.noted 1)) (.ref (.noted 2))))]
defcard 167 "Thranduil, the Elvenking" "{2}{B}{G}{U}" "Legendary Creature — Elf Noble" 5/6 [
  selfHas [.activatedAbilitiesOf (.all .graveyard (.owned &&& .tribe .elf))],
  whenever (.enters (.legendary &&& .tribe .elf &&& .yours &&& .other)) (.draw .you 2 >> .discard .you 1)]
defcard 168 "Thranduil's Company" "{2}{G}{U}" "Creature — Elf Soldier" 3/4 [
  static (.player .you (.extraLands 1)) (youControl (.tribe .elf &&& .other)),
  landfall (grow T 2 >> gain T [.has .vigilance]) [tgt .mine]]
defcard 169 "Tom, Bert, and William" "{3}{B}{G}" "Legendary Creature — Troll" 5/5 [
  act [.mana (mana! "{1}"), .sacrifice 1 (.creature &&& .other)] (.draw .you (.stat .power .paid) >> .discard .you 1),
  dies (.toBattlefield (.ref .eventCard) (underYou := true) (mods := [.setTypes [.artifact]]))
    (cond := .isA .event .creature)]

end MTG.Cards.HOB
