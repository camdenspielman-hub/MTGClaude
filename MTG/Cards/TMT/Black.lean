import MTG.Cards.Registry
import MTG.Cards.TMT.Tokens

/-! # Teenage Mutant Ninja Turtles: black cards -/

namespace MTG.Cards.TMT
open Filter Ability

/-- a nonlegendary token copy that is a Mutant as well -/
def mutantClone (r : Ref) : Effect :=
  .createCopy .you 1 r [.removeSupertypes [.legendary], .addSubtypes [.creature .mutant]]

defcard 57 "Anchovy & Banana Pizza" "{2}{B}{B}" "Artifact — Food" [etb (.destroy T) [tgt .creature], eatIt]
defcard 58 "Armaggon, Future Shark" "{6}{B}{B}" "Legendary Creature — Shark Horror Mutant" 9/6 [.flash,
  etb (.destroy T) [upTo 3 .creature]]
defcard 59 "Bebop, Warthog Warrior" "{4}{B}" "Legendary Creature — Boar Mutant Warrior" 5/4 [.menace,
  teamHas (.tribe .rhino &&& .yours) [.has .menace], .cycling (mana! "{2}") (ECL.landType .swamp)]
defcard 60 "The Cloning of Shredder" "{4}{B}{B}" "Enchantment — Saga" [
  chapter [1] (.exile T >> mutantClone .target) [ECL.fromYard .creature],
  chapter [2, 3] (.oneOf (.all .exile (.exiledWith .self)) >> mutantClone .it)]
defcard 61 "Death in the Family" "{1}{B}" "Instant" [spell (.exile T) [tgt (.creature &&& .mvLE 3)]]
defcard 62 "Dream Beavers" "{B}" "Creature — Beaver Nightmare" 1/1 [.flying, etb (drain 1 >> .scry 1)]
defcard 63 "Foot Mystic" "{3}{B}" "Creature — Human Ninja Warlock" 2/4 [.lifelink,
  etb (make 1 ninja11) (cond := vanished)]
defcard 64 "Insectoid Exterminator" "{2}{B}" "Creature — Insect Mutant" 2/2 [.flying, disappear (.scry 1)]
defcard 65 "Lord Dregg, Insect Invader" "{3}{B}" "Legendary Creature — Insect Warrior" 3/2 [.flying,
  disappear (make 1 insect11), act [.mana (mana! "{3}{G}"), .sacrifice 1 .token] (.draw .you 1)]
defcard 66 "Madame Null, Power Broker" "{2}{B}" "Legendary Creature — Demon Advisor" 1/3 [.deathtouch,
  whenever (.enters (.mine &&& .other)) (.noteNumber .self (.stat .power .event) >>
    .mayPay .you [.life (.notedNumber .self)] (grow (.ref .event) (.notedNumber .self)) .skip)]
defcard 67 "Ninja Teen" "{2}{B}" "Enchantment — Class" ([whenever (.leaves .mine) (.loseLife .opponents 1)] ++
  classLevel 2 [.mana (mana! "{1}{B}")] [teamGets .mine 1 0 [.has .menace]] ++
  classLevel 3 [.mana (mana! "{B}")] [
    static (.modifyIn .graveyard (.creature &&& .owned) [.addAbility (sneak (mana! "{3}{B}"))]),
    static (.permission { zone := .graveyard, filter := .creature &&& .owned, onlyOwn := some "sneak" })])
defcard 68 "Oroku Saki, Shredder Rising" "{2}{B}" "Legendary Creature — Human Ninja" 3/1 [sneak (mana! "{1}{B}"),
  hitsPlayer (.draw .you 1 >> .loseLife .you 1)]
defcard 69 "Pain 101" "{1}{B}" "Instant" [
  spell (gain T [.has .deathtouch, .addAbility (dies (.toBattlefield (.ref .eventCard) (tapped := true)))])
    [tgt .creature]]
defcard 70 "Paramecia Coloniex" "{1}{B}" "Creature — Zombie Worm" 2/2 [etb (.mill .you 3),
  dies (.mayDo .you (.exile (.ref .eventCard)) (.whenYouDo (Body.of (.toLibrary T .top) [ECL.fromYard .creature]))
    .skip)]
defcard 71 "Rat King, Verminister" "{1}{B}" "Legendary Creature — Rat Avatar" 1/1 [
  disappear (make 1 rat11 >> grow me),
  act [.tap, .sacrifice 3 (.tribe .rat)]
    (.toBattlefield (.union T (.all .graveyard (.owned &&& .sameNameAs .target))) (tapped := true)) [ECL.fromYard .creature]]
defcard 72 "Savanti Romero, Time's Exile" "{3}{B}{B}" "Legendary Creature — Demon Wizard" 4/4 [.trample,
  atYour .beginCombat (grow me >> .draw .you (.allCounters .self) >> .loseLife .you (.allCounters .self))]
defcard 73 "Shark Shredder, Killer Clone" "{2}{B}{B}" "Legendary Creature — Shark Octopus Ninja" 4/4 [
  sneak (mana! "{3}{B}{B}"), .firstStrike,
  hitsPlayer (.eachPlayer .event (.putOnto T { underYou := true, tapped := true, attacking := true }))
    [tgtIn .graveyard (.creature &&& .ownedBy .event) 0 1]]
defcard 74 "Shredder, Unrelenting" "{4}{B}" "Legendary Creature — Human Ninja" 6/4 [sneak (mana! "{3}{B}"),
  .deathtouch, entersOrAttacks (gain T [.has .deathtouch]) [tgt (.mine &&& .other)]]
defcard 75 "Shredder's Armor" "{1}{B}" "Artifact — Equipment" [attachedGets 2 1,
  etb (.attach .self .target) [tgt .mine],
  .keyword { kind := .equip, cost := [.sacrifice 1 (.nonland &&& .other)], perTurn := some 1 }]
defcard 76 "Shredder's Revenge" "{2}{B}" "Sorcery" [
  spellModes [mode (.discard .target 2) [tgtPlayer], mode (.draw .target 2 >> .loseLife .target 2) [tgtPlayer]]]
defcard 77 "Shredder's Technique" "{2}{B}" "Sorcery" [sneak (mana! "{B}"),
  spell (.destroy T >> .whenC (.isA .it .enchantment) (.loseLife .you 2)) [tgt (.creature ||| .enchantment)]]
defcard 78 "South Wind Avatar" "{3}{B}" "Creature — Snake Spirit Avatar" 3/4 [.deathtouch,
  whenever (.dies (.mine &&& .other)) (.gainLife .you (.stat .toughness .event)),
  whenever (.gainsLife .you) (.loseLife .opponents 1)]
defcard 79 "Splinter, Hamato Yoshi" "{1}{B}" "Legendary Creature — Mutant Ninja Rat" 1/3 [sneak (mana! "{B}"),
  .menace, teamGets (.tribe .ninja &&& .yours &&& .other) 1 1]
defcard 80 "Splinter's Technique" "{3}{B}" "Sorcery" [sneak (mana! "{1}{B}"), spell (.search .you .any 1 .hand)]
defcard 81 "Squirrelanoids" "{B}" "Creature — Squirrel Mutant" 1/1 [.deathtouch]
defcard 82 "Stomped by the Foot" "{1}{B}" "Instant" [.kwCost .kicker [.sacrifice 1 (.artifact ||| .creature)],
  spell (.ite .kicked (pump T (-5) (-5)) (pump T (-2) (-2))) [tgt .creature]]
defcard 83 "Super Shredder" "{1}{B}" "Legendary Creature — Mutant Ninja Human" 1/1 [.menace,
  whenever (.leaves .other) (grow me)]
defcard 84 "Tunnel Rats" "{1}{B}" "Creature — Rat" 2/2 [
  .activated { cost := [.mana (mana! "{4}{B}")], zone := .graveyard
               body := Body.of (.toBattlefield me (tapped := true)) }]

end MTG.Cards.TMT
