import MTG.Cards.Registry
import MTG.Cards.FDN.ExtraWUB
import MTG.Cards.HOB.Tokens

/-! # The Hobbit: red cards -/

namespace MTG.Cards.HOB
open Filter Ability
open ECL (landType)
open FDN (exileIfItDies)

defcard 87 "Balin, Loremaster" "{3}{R}{R}" "Legendary Creature — Dwarf Bard" 4/4 [storied,
  whenever (.enters (.self ||| (.tribe .dwarf &&& .yours)))
    (let n := .count (.ref (.noted 0))
     .mayDo .you (.discardHand .you) (.note 0) .skip >> .draw .you n >> .whenC story (damageEach .opponents n))]
defcard 88 "Bombur, Gentle Dreamer" "{2}{R}" "Legendary Creature — Dwarf Bard" 5/3 [storied,
  selfHas [.quality .staysTapped] (~~~story)]
defcard 89 "Bothersome Noisemaker" "{1}{R}" "Creature — Goblin Bard" 2/2 [whenever (.casts .you .noncreature) (goblins 1)]
defcard 90 "Burn, Burn, Tree and Fern" "{3}{R}" "Enchantment — Saga" [chapter [1] (damageTo T 6) [tgt .enemy],
  chapter [2] (.destroy T) [tgt (.artifact &&& .theirs)], chapter [3, 4] (.addMana (.exactly [.color .red]))]
defcard 91 "Dáin Ironfoot" "{2}{R}" "Legendary Creature — Dwarf Warrior" 1/4 [
  etb (make 1 axe >> .whenC (.cmp .thatMuch .ge 1) (.whenYouDo (Body.of (.attach .it .target) [tgt .mine]))),
  attacks (gain (field (.creature &&& .attacking &&& .equipped)) [.has .doubleStrike])]
defcard 92 "Desert Were-Worm" "{4}{R}{R}" "Creature — Dragon Wurm" 0/5 [
  selfGets (2 * countField (landType .mountain &&& .yours)) 0,
  whenever youAttack (.untap (field (.creature &&& .attacking)) >> .extraCombat false)
    (given := .cmp (.total .power (field (.mine &&& .attacking))) .ge 12 &&& .cmp (.thisTurn .attackPower .you) .lt 12)]
defcard 93 "Desolation of Smaug" "{2}{R}{R}" "Sorcery" [spell (damageTo (field (.creature &&& ~~~.tribe .dragon)) 3 >>
  .times 4 (.addMana (.anyOneColor 1) { onlyCast := some (.tribe .dragon) }))]
defcard 94 "Dori, Bearer of Friends" "{2}{R}" "Legendary Creature — Dwarf Warrior" 3/2 [.trample, etb (make 1 treasure)]
defcard 95 "Dwarven Mauler" "{R}" "Creature — Dwarf Warrior" 2/1 [
  static (.abilityCost .you .any (some .equip) (.less 2) (about := .targeting .self))]
defcard 96 "Gandalf, Goblins' Bane" "{2}{R}" "Legendary Creature — Avatar Wizard" 2/3 [
  whenever (.casts .you .noncreature) (pump me 1 1 >> damageEach .opponents 1)]
  adventure "Flameshape" "{1}{R}" "Sorcery — Adventure" [spell (.lookAt (.top .you 2) >> .exileFaceDown it (some .you) >>
    .mayPlay it { playIt with cond := youControl (.tribe .wizard) } .forever)]
defcard 97 "Gandalf, Spark Starter" "{4}{R}{R}" "Legendary Creature — Avatar Wizard" 4/3 [.reach,
  etb (.damageDivided .self 0) [{ anyTarget with hi := 3, divide := some 3 }]]
defcard 98 "Getaway Barrel" "{3}{R}" "Artifact" [dies (.reveal (.top .you 13) >> .note 0 >>
  .atRandom (.only it .creature) 1 >> .toBattlefield it >> .toLibrary (.all .library (.is (.noted 0))) .bottomRandom)]
defcard 99 "Glóin the Mighty" "{3}{R}" "Legendary Creature — Dwarf Warrior" 4/3 [
  atYour .main1 (.addMana (.exactly [.color .red, .color .red]))]
  adventure "Easy Pickings" "{2}{R}" "Sorcery — Adventure" [spell (damageTo (field .enemy) 1)]
defcard 100 "Goblin-town Flunkies" "{1}{R}" "Creature — Goblin Soldier" 1/1 [.haste, etb (goblins 1)]
defcard 101 "Gundabad Opportunist" "{3}{R}" "Creature — Goblin Rogue" 4/2 [etb exileAndPlay]
defcard 102 "Iron Hills Stalwart" "{4}{R}" "Creature — Dwarf Warrior" 4/5 [.reach, .trample,
  etb (.attach .target (.target 1)) [tgt (equipment &&& .yours), upTo 1 .mine]]
-- whoever looks through the library may still take a card from hand
defcard 103 "Last Light of Durin's Day" "{1}{R}" "Enchantment" [
  whenever (.enters (landType .mountain &&& .yours)) (.putCounters me (.named "quest") 1 >>
    .whenC (.cmp (.counters (.named "quest") .self) .ge 6) (sacThis (
      let fromHand : Effect := .chooseObjects .you .hand (.owned &&& .tribe .dragon) 0 1 >> .toBattlefield it
      .choose .you "hand" fromHand "library"
        (.find .you (.tribe .dragon) 1 >> .ite (.cmp .thatMuch .ge 1) (.toBattlefield it) fromHand >> .shuffle .you)))),
  .cycling (mana! "{2}") (landType .mountain)]
defcard 104 "The Misty Mountains Cold" "{2}{R}" "Enchantment — Saga" [chapter [1, 2, 3, 4]
  (make 1 treasure >> .whenC (.cmp (.count (field treasures)) .ge 4) (sacThis (make 1 dragon66)))]
defcard 105 "Misty Mountains Raider" "{4}{R}" "Creature — Goblin Soldier" 4/4 [whenever youAttack (goblins 2)]
defcard 106 "Óin the Brave" "{1}{R}" "Legendary Creature — Dwarf Warrior" 1/3 [storied,
  selfGets 1 0 [.has .haste] story, act [.mana (mana! "{1}"), .tap, .discard 1 .any] (.draw .you 1)]
defcard 107 "Pinecone Strike" "{1}{R}" "Instant" [spellModes [
  mode (damageTo T 3 >> exileIfItDies T) [tgt .creature], mode (.destroy T) [tgt (.artifact &&& .token)]] 1 2]
defcard 108 "Ragged Short Spear" "{1}{R}" "Artifact — Equipment" [
  etb (.mayDo .you (.discard .you 1) (.draw .you 2) .skip), attachedGets 2 0, .equip (mana! "{3}")]
defcard 109 "Smaug, the Great Calamity" "{5}{R}{R}" "Legendary Creature — Dragon" 5/5 [.flying]
  adventure "Spew Flame" "{4}{R}" "Sorcery — Adventure" [spell (damageTo T 5) [tgt .creature]]
defcard 110 "Smaug the Magnificent" "{2}{R}{R}" "Legendary Creature — Dragon" 4/3 [.flying, .haste,
  attacks (damageAny (countField treasures)) [anyTarget], atYour .upkeep (make 1 treasure)]
defcard 111 "Smaug's Fury" "{1}{R}" "Instant" [spell (pump T 3 0 [.has .reach, .has .firstStrike]) [tgt .creature]]
defcard 112 "Snowslope Hunter" "{2}{R}" "Creature — Goblin Ranger" 2/3 [
  .activated { cost := [.sacrifice 1 ((.creature ||| .artifact) &&& .other)], perTurn := some 1, yourTurnOnly := true
               body := Body.of exileAndPlay }]
defcard 113 "Stone-Giant of High Pass" "{5}{R}{R}" "Creature — Giant" 7/7 [whenever arrivesOrAttacks (make 1 stoneBoulder),
  act [.mana (mana! "{2}{R}"), .sacrifice 1 .artifact] (damageAny 4) [anyTarget]]
-- notes: 0 is the Equipment not attached to that creature yet, 1 is the creature
defcard 114 "Thorin, Mountain-king" "{3}{R}" "Legendary Creature — Dwarf Noble" 3/4 [.trample,
  etb (.consider (.only T (~~~.attachedTo (.target 1))) >> .note 0 >> .consider T2 >> .note 1 >>
      .attach .target (.target 1) >>
      .whenC (.cmp (.count (.only (.ref (.noted 0)) (.attachedTo (.target 1)))) .ge 1)
        (.whenYouDo (Body.of (.damage (.noted 1) (some T) none (.stat .power (.noted 1))) [upTo 1 .creature])))
    [upTo anyNumber (equipment &&& .yours), tgt .mine]]
defcard 115 "Tidings of War" "{R}" "Sorcery" [spell (goblins (.ite castFromYard 3 1)), .flashback [.mana (mana! "{3}{R}")]]

end MTG.Cards.HOB
