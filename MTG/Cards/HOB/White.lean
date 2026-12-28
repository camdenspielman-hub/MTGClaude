import MTG.Cards.Registry
import MTG.Cards.HOB.Tokens

/-! # The Hobbit: white cards -/

namespace MTG.Cards.HOB
open Filter Ability
open ECL (fromYard landType)

defcard 4 "Belladonna Took" "{1}{W}" "Legendary Creature — Halfling Citizen" 2/2 [
  whenever (.enters (.token &&& .yours)) (.whenC (.cmp .timesResolved .eq 1) (.gainLife .you 1) >>
    .whenC (.cmp .timesResolved .eq 2) (.draw .you 1) >>
    .whenC (.cmp .timesResolved .eq 3) (grow (field .mine)))]
defcard 5 "Bilbo's Gambit" "{1}{W}" "Instant" (giftSpell giftTreasure
  (.toHand T >> .whenC (.paid "gift") (.playerGets .each (.cantCast .any) .endOfTurn)) [tgtSpell])
defcard 6 "Bofur, Reliable Guardian" "{W}" "Legendary Creature — Dwarf Scout" 1/1 [.lifelink]
  adventure "Concerted Care" "{1}{W}" "Instant — Adventure" [
    spell (gain T [.has .hexproof, .has .indestructible]) [tgt ((.artifact ||| .creature) &&& .yours)]]
defcard 7 "Celebrate the Mountain-king" "{3}{W}" "Enchantment" [
  etb (.exileUntilLeaves T)
    [{ upTo (.countPlayers .opponents) (.nonland &&& .theirs) with differentControllers := true }],
  etb Act.recruit]
defcard 8 "Dáin, Lord of the Iron Hills" "{1}{W}" "Legendary Creature — Dwarf Noble" 2/2 [.vigilance, storied,
  static (.attackCost .creature true [.mana (mana! "{1}")]) story]
defcard 9 "Dwarven Provisioner" "{1}{W}" "Creature — Dwarf Citizen" 2/2 [
  act [.mana (mana! "{3}{W}")] (pump (field .mine) 1 1)]
defcard 10 "Dwarven Shortsword" "{3}{W}" "Artifact — Equipment" [
  etb (make 1 dwarf22 >> .attach .self .it), attachedGets 1 2, .equip (mana! "{2}")]
defcard 11 "Eagle of the Great Shelf" "{4}{W}" "Creature — Bird Soldier" 2/5 [.flying,
  attacks (pump me (countField (.mine &&& .other)) (countField (.mine &&& .other)))]
defcard 12 "The Eagles Are Coming!" "{1}{W}" "Instant" [.kicker (mana! "{2}{W}{W}"),
  spell (.toHand T >> .delayed (.begins .upkeep .each) (Body.of (make .thatMuch birdSoldier44)))
    [tgt (.creature &&& .owned) (.ite .kicked 0 1) (.ite .kicked anyNumber 1)]]
defcard 13 "Esgaroth Garrison" "{4}{W}" "Creature — Human Soldier" 0/5 [
  staticIn everywhere (.defines [.setPT (some (countField .mine)) none]), etb Act.recruit]
defcard 14 "Fíli the Pathfinder" "{3}{W}" "Legendary Creature — Dwarf Scout" 2/2 [storied,
  teamGets .mine 1 1 [] story,
  whenever (.enters (.self ||| (.tribe .dwarf &&& .nontoken &&& .yours))) (make 1 dwarf22)]
defcard 15 "Gleaming Splendor" "{1}{W}" "Enchantment" [
  whenever (.draws .opponents) (make 1 treasure) (given := .cmp (.thisTurn .cardsDrawn .event) .eq 2),
  act [.mana (mana! "{2}{W}")] (.draw .target 1) [{ tgtPlayer with lo := 2, hi := 2 }]]
defcard 16 "Iron Hills Blacksmith" "{1}{W}" "Creature — Dwarf Artificer" 1/1 [.doubleStrike, etb (make 1 axe)]
defcard 17 "Kíli the Resourceful" "{1}{W}" "Legendary Creature — Dwarf Scout" 1/2 [storied,
  static (.otherAbilityCost .you .equip [.mana (mana! "{0}")]) (story &&& .cmp (.happened (.does .you .equip)) .eq 0),
  whenever (.enters ((.tribe .dwarf ||| equipment) &&& .yours &&& .other)) (.draw .you 1) (perTurn := some 1)]
defcard 18 "Lake-town Lookout" "{W}" "Creature — Human Scout" 1/1 [dies Act.recruit]
defcard 19 "Lake-town Toymaker" "{3}{W}" "Creature — Human Artificer" 3/4 [
  atYour .beginCombat (pump T 3 0 [.has .firstStrike]) [tgt (.mine &&& .other)]
    (cond := .cmp (.thisTurn .cardsDrawn .you) .ge 2)]
defcard 20 "Magnificent End" "{4}{W}" "Instant" [costsLess 3 (.isA .self (.targeting (.creature &&& .tapped))),
  spell (damageTo T 5) [tgt .creature]]
defcard 21 "Moment of Glory" "{W}" "Sorcery" [
  spell (grow T >> .whenC castFromYard (grow (field (.mine &&& ~~~.is .target)))) [tgt .mine],
  .flashback [.mana (mana! "{4}{W}")]]
defcard 22 "The Mountain-king's Return" "{2}{W}" "Enchantment — Saga" [chapter [1] Act.recruit,
  chapter [2] (.toBattlefield T) [fromYard (.creature &&& .mvLE 3)], chapter [3] (grow T) [upTo 1 .creature]]
defcard 23 "Ori, Keeper of Songs" "{2}{W}" "Legendary Creature — Dwarf Bard" 3/3 [storied,
  selfGets 1 0 [.has .vigilance] story]
defcard 24 "The Queen of Dale" "{1}{W}" "Legendary Creature — Human Noble" 2/1 [
  whenever (.casts .opponents .noncreature) Act.recruit (given := .cmp (.happened (.casts .event .noncreature)) .eq 1)]
defcard 25 "Roads Go Ever, Ever On" "{1}{W}" "Enchantment — Saga" [
  chapter [1] (.search .you (.basicLand &&& landType .plains) 2 .exile >> .gainLife .you 2),
  chapter [2, 3] (.chooseObjects .you .exile (.exiledWith .self) 1 1 >> .toHand it),
  chapter [4] (
    let n := countField (landType .plains &&& .yours)
    .delayed youAttack (Body.of (pump T n n) [tgt .mine]) (once := false) .endOfTurn)]
defcard 26 "Settle the Wreckage" "{2}{W}{W}" "Instant" [
  spell (.exile (field (.creature &&& .attacking &&& .controlledBy .target)) >> .note 0 >>
    .mayDo .target (.search .target .basicLand (.count (.ref (.noted 0))) .battlefield (tapped := true)) .skip .skip)
    [tgtPlayer]]
defcard 27 "Stone by Sunlight" "{1}{W}" "Instant" [spellModes [
  mode (.destroy T) [tgt (.creature &&& .powerGE 4)],
  mode (gain T [.addTypes [.artifact], .has .indestructible]) [tgt .creature]]]
defcard 28 "Thorin's Last Stand" "{2}{W}{W}" "Instant" [spellModes [mode (pump (field .mine) 2 1),
  mode (.destroy T >> .gainLife .you 2) [tgt (.artifact ||| .enchantment)]]]
defcard 29 "An Unexpected Party" "{2}{W}{W}" "Enchantment" [static (.replacement (.asEnters .creatureType)),
  teamGets (.mine &&& .chosenType) 2 2]
  adventure "At the Door" "{X}{2}{W}" "Sorcery — Adventure" [spell (make .x dwarf22)]
defcard 30 "Velvetwing Butterflies" "{2}{W}" "Creature — Insect" 2/2 [.flying]
  adventure "Gaze in Wonder" "{1}{W}" "Instant — Adventure" [spell (.tap T) [tgt .creature 1 2]]
defcard 31 "Vow to Erebor" "{1}{W}" "Instant" [
  spell (.untap T >> pump T 2 2 >> .whenC (.isA .target (.tribe .dwarf))
    (.chooseObjects .you .battlefield (equipment &&& .yours) 0 1 >> .attach .it .target)) [tgt .mine]]

end MTG.Cards.HOB
