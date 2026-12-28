import MTG.Test.TMT.Blue

/-! # Scenarios for Teenage Mutant Ninja Turtles: black cards -/

namespace MTG.Test.TMT
open MTG.Cards

/-- A permanent of yours leaves the battlefield. -/
def gone : List Say := [.cast "Unsummon", .pick ["Bear Cub"], .resolve]

private def black1 : List Test := [
  p "Anchovy & Banana Pizza" { hand := ["Anchovy & Banana Pizza"], theirs := ["Serra Angel"] }
    [.cast "Anchovy & Banana Pizza", .pick ["Serra Angel"], .resolve, .use "Anchovy & Banana Pizza"]
    fun r => [yard r "Serra Angel" == 1, r.life 0 == 23, yard r "Anchovy & Banana Pizza" == 1, tappedLands r == 6],
  p "Armaggon, Future Shark" { hand := ["Armaggon, Future Shark"], field := ["Swab Goblin"], theirs := ["Serra Angel", "Bear Cub", "Savannah Lions", "Healer's Hawk"] }
    (theirMain ++ [.cast "Armaggon, Future Shark", .pick ["Serra Angel", "Bear Cub", "Savannah Lions"]])
    fun r => [r.game.turn == 6, yard r "Serra Angel" == 1, yard r "Bear Cub" == 1, yard r "Savannah Lions" == 1, onField r "Healer's Hawk" == 1, onField r "Swab Goblin" == 1],
  p "Armaggon spares everybody" { hand := ["Armaggon, Future Shark"], field := ["Swab Goblin"] } [.cast "Armaggon, Future Shark", .pick []]
    fun r => [onField r "Swab Goblin" == 1, onField r "Armaggon, Future Shark" == 1],
  p "Bebop, Warthog Warrior" { field := ["Bebop, Warthog Warrior", "Zoo Escapees", "Bear Cub"], theirs := ["Rocksteady, Crash Courser"] } []
    fun r => [r.has "Zoo Escapees" .menace, r.has "Bebop, Warthog Warrior" .menace, !r.has "Bear Cub" .menace, !r.has "Rocksteady, Crash Courser" .menace],
  p "Bebop, swampcycling" { hand := ["Bebop, Warthog Warrior"], library := ["Opt", "Swamp"] } [.use "Bebop, Warthog Warrior", .pick ["Swamp"]]
    fun r => [inHand r "Swamp" == 1, yard r "Bebop, Warthog Warrior" == 1],
  p "The Cloning of Shredder" { hand := ["The Cloning of Shredder"], yard := ["Shredder, Unrelenting", "Opt"] }
    [.cast "The Cloning of Shredder", .pick ["Shredder, Unrelenting"]]
    fun r => [exiled r "Shredder, Unrelenting" == 1, r.pt "Shredder, Unrelenting" == some (6, 4), hasType r "Shredder, Unrelenting" .mutant, hasType r "Shredder, Unrelenting" .human],
  p "The Cloning of Shredder goes on" { hand := ["The Cloning of Shredder"], yard := ["Shredder, Unrelenting"] }
    ([.cast "The Cloning of Shredder", .pick ["Shredder, Unrelenting"]] ++ nextMain ++ nextMain)
    fun r => [onField r "Shredder, Unrelenting" == 3, yard r "The Cloning of Shredder" == 1, exiled r "Shredder, Unrelenting" == 1],
  p "Death in the Family" { hand := ["Death in the Family"], theirs := ["Serra Angel", "Bear Cub"] } [.cast "Death in the Family", .pick ["Serra Angel", "Bear Cub"]]
    fun r => [exiled r "Bear Cub" == 1, onField r "Serra Angel" == 1],
  p "Dream Beavers" { hand := ["Dream Beavers"], library := ["Opt", "Stab"] } [.cast "Dream Beavers", .pick ["Opt"]]
    fun r => [r.life 0 == 21, r.life 1 == 19, onTop r 1 == ["Stab"], r.has "Dream Beavers" .flying],
  p "Foot Mystic" { field := ["Bear Cub"], hand := ["Foot Mystic", "Unsummon"] } (gone ++ [.cast "Foot Mystic"])
    fun r => [r.pt "Ninja" == some (1, 1), r.has "Foot Mystic" .lifelink],
  p "Foot Mystic, nobody has left" { field := ["Bear Cub"], hand := ["Foot Mystic"] } [.cast "Foot Mystic"]
    fun r => [onField r "Ninja" == 0, onField r "Foot Mystic" == 1],
  p "Foot Mystic and somebody else's loss" { hand := ["Foot Mystic", "Unsummon"], theirs := ["Bear Cub"] } (gone ++ [.cast "Foot Mystic"])
    fun r => [onField r "Ninja" == 0, inHand r "Bear Cub" 1 == 1],
  p "Insectoid Exterminator" { field := ["Insectoid Exterminator", "Bear Cub"], hand := ["Unsummon"], library := ["Opt", "Stab"] } (gone ++ [.pick ["Opt"]])
    fun r => [onTop r 1 == ["Stab"], r.game.step == .endStep],
  p "Insectoid Exterminator, nobody has left" { field := ["Insectoid Exterminator", "Bear Cub"], library := ["Opt", "Stab"] } [.wait .endStep]
    fun r => [r.asked.isEmpty, onTop r 1 == ["Opt"]],
  p "Lord Dregg, Insect Invader" { field := ["Lord Dregg, Insect Invader", "Bear Cub"], hand := ["Unsummon"] }
    (gone ++ [.wait .endStep, .use "Lord Dregg, Insect Invader"])
    fun r => [onField r "Insect Warrior" == 0, r.handSize 0 == 2, tappedLands r == 5],
  p "Lord Dregg, one insect" { field := ["Lord Dregg, Insect Invader", "Bear Cub"], hand := ["Unsummon"] } (gone ++ [.wait .endStep])
    fun r => [r.pt "Insect Warrior" == some (1, 1), r.has "Insect Warrior" .flying],
  cannot <| p "Lord Dregg needs a token" { field := ["Lord Dregg, Insect Invader", "Bear Cub"] } [.use "Lord Dregg, Insect Invader"]
    fun r => [onField r "Insect Warrior" == 0, onField r "Bear Cub" == 1],
  p "Madame Null, Power Broker" { field := ["Madame Null, Power Broker"], hand := ["Bear Cub"] } [.cast "Bear Cub", .yes]
    fun r => [r.life 0 == 18, r.pt "Bear Cub" == some (4, 4)],
  p "Madame Null doesn't pay" { field := ["Madame Null, Power Broker"], hand := ["Bear Cub"] } [.cast "Bear Cub", .no]
    fun r => [r.life 0 == 20, r.pt "Bear Cub" == some (2, 2)],
  p "Madame Null can't pay" { field := ["Madame Null, Power Broker"], hand := ["Bear Cub"], life := 1 } [.cast "Bear Cub", .yes]
    fun r => [r.life 0 == 1, r.pt "Bear Cub" == some (2, 2)],
  p "Ninja Teen" { field := ["Ninja Teen", "Bear Cub"], theirs := ["Savannah Lions"], hand := ["Unsummon", "Unsummon"] }
    (gone ++ [.cast "Unsummon", .pick ["Savannah Lions"]])
    fun r => [r.life 1 == 19, r.life 0 == 20, r.pt "Ninja Teen" == none],
  p "Ninja Teen, level 2" { field := ["Ninja Teen", "Bear Cub"], theirs := ["Savannah Lions"] } [.use "Ninja Teen"]
    fun r => [r.pt "Bear Cub" == some (3, 2), r.has "Bear Cub" .menace, r.pt "Savannah Lions" == some (2, 1)],
  -- level 2, level 3 and the sneak cost make 7 mana; the Savannah Lions that return to the hand cost the opponent a life
  p "Ninja Teen, level 3" { field := ["Ninja Teen", "Savannah Lions"], yard := ["Bear Cub"] }
    [.use "Ninja Teen", .resolve, .use "Ninja Teen", .resolve, .attack ["Savannah Lions"], .wait .declareBlockers, .cast "Bear Cub", .wait .endCombat]
    fun r => [r.life 1 == 16, inHand r "Savannah Lions" == 1, r.tapped "Bear Cub", tappedLands r == 7],
  cannot <| p "Ninja Teen, only by sneaking" { field := ["Ninja Teen", "Savannah Lions"], yard := ["Bear Cub"] }
    [.use "Ninja Teen", .resolve, .use "Ninja Teen", .resolve, .cast "Bear Cub"]
    fun r => [yard r "Bear Cub" == 1],
  p "Oroku Saki, Shredder Rising" { field := ["Oroku Saki, Shredder Rising"] } [.attack ["Oroku Saki, Shredder Rising"], .wait .endCombat]
    fun r => [r.life 1 == 17, r.life 0 == 19, r.handSize 0 == 1],
  p "Oroku Saki, sneaking" { field := ["Bear Cub"], hand := ["Oroku Saki, Shredder Rising"] } (sneakIn "Oroku Saki, Shredder Rising" ++ [.wait .endCombat])
    fun r => [r.life 1 == 17, r.life 0 == 19, r.handSize 0 == 2],
  p "Pain 101" { field := ["Bear Cub"], hand := ["Pain 101", "Stab"] } [.cast "Pain 101", .pick ["Bear Cub"], .resolve, .cast "Stab", .pick ["Bear Cub"]]
    fun r => [r.pt "Bear Cub" == some (2, 2), r.tapped "Bear Cub", !r.has "Bear Cub" .deathtouch],
  p "Pain 101 for somebody else" { hand := ["Pain 101", "Stab"], theirs := ["Bear Cub"] }
    [.cast "Pain 101", .pick ["Bear Cub"], .resolve, .cast "Stab", .pick ["Bear Cub"]] fun r => [controls r "Bear Cub" 1 == 1, r.tapped "Bear Cub"],
  p "Paramecia Coloniex" { hand := ["Paramecia Coloniex", "Stab"], library := ["Serra Angel", "Opt", "Bear Cub", "Unsummon"] }
    [.cast "Paramecia Coloniex", .resolve, .cast "Stab", .pick ["Paramecia Coloniex"], .yes, .pick ["Serra Angel"]]
    fun r => [exiled r "Paramecia Coloniex" == 1, onTop r 2 == ["Serra Angel", "Unsummon"], yard r "Bear Cub" == 1, yard r "Opt" == 1],
  p "Paramecia Coloniex stays in the graveyard" { field := ["Paramecia Coloniex"], hand := ["Stab"], yard := ["Serra Angel"] }
    [.cast "Stab", .pick ["Paramecia Coloniex"], .no]
    fun r => [yard r "Paramecia Coloniex" == 1, yard r "Serra Angel" == 1] ]

private def black2 : List Test := [
  p "Rat King, Verminister" { field := ["Rat King, Verminister", "Bear Cub"], hand := ["Unsummon"] } (gone ++ [.wait .endStep])
    fun r => [r.pt "Rat" == some (1, 1), r.pt "Rat King, Verminister" == some (2, 2)],
  p "Rat King, nobody has left" { field := ["Rat King, Verminister", "Bear Cub"] } [.wait .endStep]
    fun r => [onField r "Rat" == 0, r.pt "Rat King, Verminister" == some (1, 1)],
  p "Rat King calls" { field := ["Rat King, Verminister", "Tunnel Rats", "Tunnel Rats", "Tunnel Rats"], yard := ["Bear Cub", "Bear Cub", "Serra Angel"], theirYard := ["Bear Cub"] }
    [.use "Rat King, Verminister", .pick ["Bear Cub"], .pick ["Tunnel Rats", "Tunnel Rats", "Tunnel Rats"]]
    fun r => [controls r "Bear Cub" == 2, allTapped r "Bear Cub", yard r "Tunnel Rats" == 3, yard r "Bear Cub" == 1, yard r "Serra Angel" == 1, r.tapped "Rat King, Verminister"],
  cannot <| p "Rat King needs three Rats" { field := ["Rat King, Verminister", "Tunnel Rats", "Bear Cub"], yard := ["Bear Cub"] } [.use "Rat King, Verminister"]
    fun r => [yard r "Bear Cub" == 1],
  p "Savanti Romero, Time's Exile" { field := ["Savanti Romero, Time's Exile"] } [.wait .beginCombat, .wait .main2]
    fun r => [r.pt "Savanti Romero, Time's Exile" == some (5, 5), r.handSize 0 == 1, r.life 0 == 19],
  p "Shark Shredder, Killer Clone" { field := ["Shark Shredder, Killer Clone"], yard := ["Serra Angel"], theirYard := ["Bear Cub", "Opt"] }
    [.attack ["Shark Shredder, Killer Clone"], .pick ["Serra Angel", "Bear Cub"], .wait .combatDamage]
    fun r => [controls r "Bear Cub" == 1, r.tapped "Bear Cub", isAttacking r "Bear Cub", yard r "Serra Angel" == 1],
  p "Shark Shredder, sneaking" { field := ["Bear Cub"], hand := ["Shark Shredder, Killer Clone"], theirYard := ["Savannah Lions"] }
    (sneakIn "Shark Shredder, Killer Clone" ++ [.pick [], .wait .endCombat])
    fun r => [r.life 1 == 16, yard r "Savannah Lions" == 1, tappedLands r == 5],
  p "Shredder, Unrelenting" { field := ["Bear Cub"], hand := ["Shredder, Unrelenting"], theirs := ["Serra Angel"] } [.cast "Shredder, Unrelenting", .pick ["Bear Cub"]]
    fun r => [r.has "Bear Cub" .deathtouch, r.has "Shredder, Unrelenting" .deathtouch],
  p "Shredder, Unrelenting, attacks" { field := ["Bear Cub", "Savannah Lions", "Shredder, Unrelenting"] }
    [.attack ["Shredder, Unrelenting"], .pick ["Savannah Lions"], .wait .endCombat]
    fun r => [r.has "Savannah Lions" .deathtouch, !r.has "Bear Cub" .deathtouch, r.life 1 == 14],
  p "Shredder, Unrelenting, sneaking" { field := ["Bear Cub", "Savannah Lions"], hand := ["Shredder, Unrelenting"] }
    (sneakIn "Shredder, Unrelenting" ++ [.pick ["Savannah Lions"], .wait .endCombat])
    fun r => [r.has "Savannah Lions" .deathtouch, r.life 1 == 14, tappedLands r == 4],
  p "Shredder's Armor" { field := ["Bear Cub"], hand := ["Shredder's Armor"], theirs := ["Serra Angel"] } [.cast "Shredder's Armor", .pick ["Bear Cub"]]
    fun r => [r.pt "Bear Cub" == some (4, 3)],
  p "Shredder's Armor moves" { field := ["Bear Cub", "Shredder's Armor", "Goldvein Pick", "Fishing Pole"] }
    [.use "Shredder's Armor", .pick ["Bear Cub"], .pick ["Goldvein Pick"]]
    fun r => [r.pt "Bear Cub" == some (4, 3), yard r "Goldvein Pick" == 1, tappedLands r == 0],
  p "Shredder's Armor, once each turn" { field := ["Bear Cub", "Savannah Lions", "Shredder's Armor", "Goldvein Pick", "Fishing Pole"] }
    [.use "Shredder's Armor", .pick ["Bear Cub"], .pick ["Goldvein Pick"], .resolve, .use "Shredder's Armor", .pick ["Savannah Lions"], .pick ["Fishing Pole"]]
    fun r => [r.game.turn == 7, r.pt "Savannah Lions" == some (4, 2), yard r "Fishing Pole" == 1],
  p "Shredder's Revenge" { hand := ["Shredder's Revenge"], theirHand := ["Opt", "Stab", "Unsummon"] } [.cast "Shredder's Revenge", .pick ["mode 0"], .pick ["player 1"]]
    (fun r => [yard r "Stab" == 1, yard r "Opt" == 1, inHand r "Unsummon" 1 == 1]) [.pick ["Opt", "Stab"]],
  p "Shredder's Revenge, the other mode" { hand := ["Shredder's Revenge"] } [.cast "Shredder's Revenge", .pick ["mode 1"], .pick ["player 0"]]
    fun r => [r.handSize 0 == 2, r.life 0 == 18],
  p "Shredder's Technique" { hand := ["Shredder's Technique"], theirs := ["Phyrexian Arena"] } [.cast "Shredder's Technique", .pick ["Phyrexian Arena"]]
    fun r => [yard r "Phyrexian Arena" == 1, r.life 0 == 18],
  p "Shredder's Technique, sneaking" { field := ["Bear Cub"], hand := ["Shredder's Technique"], theirs := ["Serra Angel"] }
    (sneakIn "Shredder's Technique" ++ [.pick ["Serra Angel"]])
    fun r => [yard r "Serra Angel" == 1, r.life 0 == 20, tappedLands r == 1],
  p "Shredder's Technique destroys nothing" { hand := ["Shredder's Technique"], theirs := ["Darksteel Colossus"] }
    [.cast "Shredder's Technique", .pick ["Darksteel Colossus"]] fun r => [onField r "Darksteel Colossus" == 1, r.life 0 == 20],
  p "South Wind Avatar" { field := ["South Wind Avatar", "Serra Angel"], theirs := ["Bear Cub"], hand := ["Hero's Downfall", "Stab"] }
    [.cast "Hero's Downfall", .pick ["Serra Angel"], .resolve, .cast "Stab", .pick ["Bear Cub"]] fun r => [r.life 0 == 24, r.life 1 == 19, yard r "Bear Cub" == 1],
  p "Splinter, Hamato Yoshi" { field := ["Splinter, Hamato Yoshi", "Prehistoric Pet", "Bear Cub"] } []
    fun r => [r.pt "Prehistoric Pet" == some (2, 3), r.pt "Bear Cub" == some (2, 2), r.pt "Splinter, Hamato Yoshi" == some (1, 3)],
  p "Splinter, Hamato Yoshi, sneaking" { field := ["Bear Cub", "Prehistoric Pet"], hand := ["Splinter, Hamato Yoshi"] }
    [.attack ["Bear Cub", "Prehistoric Pet"], .wait .declareBlockers, .cast "Splinter, Hamato Yoshi" 1, .pick ["Bear Cub"], .wait .endCombat]
    fun r => [r.life 1 == 17, r.has "Splinter, Hamato Yoshi" .menace, tappedLands r == 1],
  p "Splinter's Technique" { hand := ["Splinter's Technique"], library := ["Opt", "Stab"] } [.cast "Splinter's Technique", .pick ["Stab"]]
    fun r => [inHand r "Stab" == 1, r.handSize 0 == 1, tappedLands r == 4],
  p "Splinter's Technique, sneaking" { field := ["Bear Cub"], hand := ["Splinter's Technique"], library := ["Opt", "Stab"] }
    (sneakIn "Splinter's Technique" ++ [.pick ["Stab"]]) fun r => [inHand r "Stab" == 1, tappedLands r == 2],
  p "Squirrelanoids" { hand := ["Squirrelanoids"] } [.cast "Squirrelanoids"] fun r => [r.has "Squirrelanoids" .deathtouch, tappedLands r == 1],
  p "Squirrelanoids block" { field := ["Bear Cub"], theirs := ["Squirrelanoids"], hand := ["Aquitect's Defenses"] }
    [.cast "Aquitect's Defenses", .pick ["Bear Cub"], .resolve, .attack ["Bear Cub"], .wait .endCombat]
    (fun r => [yard r "Bear Cub" == 1, yard r "Squirrelanoids" == 1]) [.block [("Squirrelanoids", "Bear Cub")]],
  p "Stomped by the Foot" { hand := ["Stomped by the Foot"], theirs := ["Serra Angel"] } [.cast "Stomped by the Foot", .pick ["Serra Angel"]]
    fun r => [r.pt "Serra Angel" == some (2, 2)],
  p "Stomped by the Foot, kicked" { hand := ["Stomped by the Foot"], field := ["Goldvein Pick"], theirs := ["Meteor Golem", "Serra Angel"] }
    [.cast "Stomped by the Foot", .yes, .pick ["Serra Angel"]]
    fun r => [yard r "Serra Angel" == 1, yard r "Goldvein Pick" == 1],
  p "Super Shredder" { field := ["Super Shredder", "Buzz Bots"], hand := ["Stab", "Disenchant"], theirs := ["Phyrexian Arena"] }
    [.cast "Stab", .pick ["Buzz Bots"], .resolve, .cast "Disenchant", .pick ["Phyrexian Arena"]]
    fun r => [r.pt "Super Shredder" == some (3, 3), r.has "Super Shredder" .menace],
  p "Tunnel Rats" { yard := ["Tunnel Rats"] } [.use "Tunnel Rats"] fun r => [r.pt "Tunnel Rats" == some (2, 2), r.tapped "Tunnel Rats", tappedLands r == 5] ]

private def blackRulings : List Test := [
  -- the token is not legendary, and copies of it aren't either
  p "Ruling: the clone's changes can be copied" { hand := ["The Cloning of Shredder", "Rite of Replication"], yard := ["Shredder, Unrelenting"] }
    [.cast "The Cloning of Shredder", .pick ["Shredder, Unrelenting"], .resolve, .cast "Rite of Replication", .no, .pick ["Shredder, Unrelenting"]]
    fun r => [onField r "Shredder, Unrelenting" == 2, (r.named .battlefield "Shredder, Unrelenting").all fun o => (r.game.env.chars o).hasSubtype (.creature .mutant)],
  p "Ruling: the clone enters" { hand := ["The Cloning of Shredder"], yard := ["Buzz Bots", "Dream Beavers"] } [.cast "The Cloning of Shredder", .pick ["Dream Beavers"]]
    fun r => [r.life 0 == 21, r.life 1 == 19],
  p "Ruling: Madame Null and a creature that has grown" { field := ["Madame Null, Power Broker"], hand := ["Bear Cub", "Giant Growth"] }
    [.cast "Bear Cub", .once "Bear Cub", .cast "Giant Growth", .pick ["Bear Cub"], .yes] fun r => [r.life 0 == 15, r.pt "Bear Cub" == some (10, 10)],
  p "Ruling: Madame Null and a creature that has left" { field := ["Madame Null, Power Broker"], hand := ["Bear Cub"], theirHand := ["Unsummon"] }
    [.cast "Bear Cub", .yes]
    (fun r => [r.life 0 == 18, inHand r "Bear Cub" == 1]) [.once "Bear Cub", .cast "Unsummon", .pick ["Bear Cub"]],
  p "Ruling: Ninja Teen and the card's own sneak" { field := ["Ninja Teen", "Savannah Lions"], yard := ["Leonardo, Cutting Edge"] }
    [.use "Ninja Teen", .resolve, .use "Ninja Teen", .resolve, .attack ["Savannah Lions"], .wait .declareBlockers, .cast "Leonardo, Cutting Edge" 0, .wait .endCombat]
    fun r => [r.life 1 == 17, r.life 0 == 22, r.tapped "Leonardo, Cutting Edge", tappedLands r == 4],
  p "Ruling: Ninja Teen's sneak for a card with its own" { field := ["Ninja Teen", "Savannah Lions"], yard := ["Leonardo, Cutting Edge"] }
    [.use "Ninja Teen", .resolve, .use "Ninja Teen", .resolve, .attack ["Savannah Lions"], .wait .declareBlockers, .cast "Leonardo, Cutting Edge" 1, .wait .endCombat]
    fun r => [r.life 1 == 17, r.life 0 == 22, r.tapped "Leonardo, Cutting Edge", tappedLands r == 7],
  p "Ruling: Ninja Teen and the disappearance of a creature that sneaks away" { field := ["Ninja Teen", "Bear Cub"], hand := ["Donatello's Technique"] }
    (sneakIn "Donatello's Technique") fun r => [r.life 1 == 19],
  p "Ruling: Pain 101 and a token" { hand := ["Release the Dogs", "Pain 101", "Stab"] }
    [.cast "Release the Dogs", .resolve, .cast "Pain 101", .pick ["Dog"], .resolve, .cast "Stab", .pick ["Dog"]] fun r => [onField r "Dog" == 3],
  p "Ruling: Savanti Romero counts all counters" { field := ["Savanti Romero, Time's Exile"] } [.wait .beginCombat, .wait .main2]
    (fun r => [r.handSize 0 == 4, r.life 0 == 16]) (fix := withCounters "Savanti Romero, Time's Exile" (.named "charge") 3),
  -- first strike damage first; the Bears have dealt none yet
  p "Ruling: what Shark Shredder brings still deals damage" { field := ["Shark Shredder, Killer Clone"], theirYard := ["Bear Cub"] }
    [.attack ["Shark Shredder, Killer Clone"], .pick ["Bear Cub"], .wait .endCombat] fun r => [r.life 1 == 14],
  p "Ruling: Shark Shredder with double strike" { field := ["Shark Shredder, Killer Clone", "Hard-Won Jitte"], theirYard := ["Bear Cub", "Savannah Lions"] }
    [.use "Hard-Won Jitte", .pick ["Shark Shredder, Killer Clone"], .resolve, .attack ["Shark Shredder, Killer Clone"], .pick ["Bear Cub"], .pick ["Savannah Lions"], .wait .endCombat]
    fun r => [r.life 1 == 10, controls r "Bear Cub" == 1, controls r "Savannah Lions" == 1],
  p "Ruling: South Wind Avatar and two creatures with lifelink" { field := ["South Wind Avatar", "Healer's Hawk", "Bishop's Soldier"] }
    [.attack ["Healer's Hawk", "Bishop's Soldier"], .wait .endCombat] fun r => [r.life 0 == 23, r.life 1 == 15],
  p "Ruling: South Wind Avatar and a shrunken creature" { field := ["South Wind Avatar", "Serra Angel"], hand := ["Giant Growth", "Hero's Downfall"] }
    [.cast "Giant Growth", .pick ["Serra Angel"], .resolve, .cast "Hero's Downfall", .pick ["Serra Angel"]] fun r => [r.life 0 == 27, r.life 1 == 19],
  p "Ruling: two disappearances, one Rat" { field := ["Rat King, Verminister", "Bear Cub", "Bear Cub"], hand := ["Unsummon", "Unsummon"] }
    (gone ++ gone ++ [.wait .endStep]) fun r => [onField r "Rat" == 1],
  p "Ruling: something left after the end step began" { field := ["Rat King, Verminister", "Bear Cub"], hand := ["Unsummon"] } ([.wait .endStep] ++ gone)
    fun r => [onField r "Rat" == 0, inHand r "Bear Cub" == 1] ]

def black : List Test := black1 ++ black2 ++ blackRulings

end MTG.Test.TMT
