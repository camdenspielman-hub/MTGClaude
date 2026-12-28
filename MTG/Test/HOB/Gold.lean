import MTG.Test.HOB.Common

/-! # Scenarios for The Hobbit: multicolored cards -/

namespace MTG.Test.HOB
open MTG.Cards

private def first : List Test := [
  p "Bard, King of Dale draws" { field := ["Bard, King of Dale"], hand := ["Opt"] } [.cast "Opt"] fun r => [r.handSize 0 == 2, r.has "Bard, King of Dale" .reach, r.has "Bard, King of Dale" .vigilance],
  p "Bard, King of Dale in the draw step" { field := ["Bard, King of Dale", "Phyrexian Arena"] } ([.wait .endStep, .wait .draw true]) fun r => [r.handSize 0 == 3, r.life 0 == 19],
  p "Bard, King of Dale and tokens" { field := ["Bard, King of Dale"], hand := ["Dragon Fodder"], theirHand := ["Dragon Fodder"] } [.cast "Dragon Fodder", .wait .endStep, .wait .endCombat]
    (fun r => [yours r "Goblin" == 4, theirs r "Goblin" == 2]) [.wait .main1 true, .cast "Dragon Fodder"],
  p "Bard the Bowman" { field := ["Bard the Bowman", "Bear Cub"], hand := ["Quick Study"] } [.cast "Quick Study", .pick ["Bear Cub"]] fun r => [r.pt "Bear Cub" == some (3, 3), r.has "Bear Cub" .lifelink, r.has "Bard the Bowman" .reach],
  p "Bard the Bowman and one card" { field := ["Bard the Bowman"], hand := ["Opt"] } [.cast "Opt"] fun r => [r.pt "Bard the Bowman" == some (1, 3)],
  p "Bard's Company, flash" { field := ["Lake-town Lookout"], hand := ["Bard's Company"], library := ["Opt"] } [.wait .upkeep, .cast "Bard's Company"]
    fun r => [r.pt "Lake-town Lookout" == some (2, 2), r.pt "Bard's Company" == some (2, 3), r.pt "Human Soldier" == some (2, 2), r.game.turn == 6],
  p "Bard's Company without a Human" { field := ["Bear Cub"], hand := ["Bard's Company"] } [.wait .upkeep, .cast "Bard's Company"] fun r => [onField r "Bard's Company" == 1, r.game.turn == 7],
  p "Bard's Company attacks" { field := ["Bard's Company"], library := ["Opt"] } [.attack ["Bard's Company"], .wait .endCombat] fun r => [onField r "Human Soldier" == 1, r.life 1 == 18],
  p "Bifur, Melodic Rider" { field := ["Bear Cub", "Dori, Bearer of Friends"], hand := ["Bifur, Melodic Rider"] } [.cast "Bifur, Melodic Rider", .pick ["Bear Cub"]] fun r => [r.pt "Bear Cub" == some (3, 3), !hasStory r],
  p "Bifur attacks with a story" { field := ["Bear Cub", "Bifur, Melodic Rider"] ++ tale } [.attack ["Bifur, Melodic Rider"], .pick ["Bear Cub"], .pick ["Bifur, Melodic Rider"], .wait .endCombat]
    fun r => [r.pt "Bear Cub" == some (3, 3), r.life 1 == 15],
  p "Bifur and another Dwarf" { field := "Bifur, Melodic Rider" :: tale, hand := ["Dori, Bearer of Friends", "Long-Bodied Grey Dog"] } [.cast "Dori, Bearer of Friends", .resolve, .cast "Long-Bodied Grey Dog"]
    fun r => [onField r "Treasure" == 3],
  p "Bolg of the North" { field := ["Serra Angel"], hand := ["Bolg of the North"], theirs := ["Savannah Lions", "Bear Cub"] } [.cast "Bolg of the North", .yes, .pick ["Bear Cub"]]
    fun r => [yard r "Serra Angel" == 1, yard r "Bear Cub" == 1, r.pt "Goblin Army" == some (2, 2)],
  p "Bolg of the North without excess" { field := ["Bear Cub"], hand := ["Bolg of the North"], theirs := ["Serra Angel"] } [.cast "Bolg of the North", .yes, .pick ["Serra Angel"]] fun r => [damageOn r "Serra Angel" == [2], onField r "Goblin Army" == 0],
  p "Bolg of the North, declined" { field := ["Bear Cub"], hand := ["Bolg of the North"], theirs := ["Savannah Lions"] } [.cast "Bolg of the North", .no] fun r => [onField r "Bear Cub" == 1, onField r "Savannah Lions" == 1],
  p "Bolg's Company" { field := ["Swab Goblin"], hand := ["Bolg's Company"] } [.cast "Bolg's Company", .resolve, .attack ["Bolg's Company"], .wait .endCombat] fun r => [r.life 1 == 18],
  p "Bolg's Company alone" { hand := ["Bolg's Company"] } [.cast "Bolg's Company"] fun r => [!r.has "Bolg's Company" .haste],
  p "Bolg's Company's mana" { field := ["Bolg's Company", "Swab Goblin"], hand := ["Bolg's Company"], noLands := true } [.special "use Bolg's Company", .cast "Bolg's Company"] fun r => [onField r "Bolg's Company" == 2, yard r "Swab Goblin" == 1],
  p "The Chief Warg" { field := ["The Chief Warg", "Serra Angel"] } [.attack ["Serra Angel"], .wait .endCombat] fun r => [r.handSize 0 == 1, r.life 0 == 19, r.has "The Chief Warg" .menace],
  p "The Chief Warg without strength" { field := ["The Chief Warg"] } [.attack ["The Chief Warg"], .wait .endCombat] fun r => [r.handSize 0 == 0, r.life 0 == 20, r.life 1 == 17],
  p "Chief Warg's Company" { field := ["Chief Warg's Company", "Wargling", "Bejeweled Warg"] } [.attack ["Chief Warg's Company"], .wait .endCombat] fun r => [r.life 1 == 15, r.has "Chief Warg's Company" .trample],
  p "Chief Warg's Company with one other Wolf" { field := ["Chief Warg's Company", "Wargling"] } [.attack ["Chief Warg's Company"], .wait .endCombat] fun r => [r.life 1 == 20],
  p "Chief Warg's Company grows" { field := ["Chief Warg's Company"] } [.wait .endStep, .wait .draw true] fun r => [r.pt "Wolf" == some (2, 2), onField r "Wolf" == 1],
  p "Dáin's Company" { hand := ["Dáin's Company"], library := ["Opt", "Bear Cub", "Well-Worn Spatula", "Dwarven Mauler", "Stab"] } [.cast "Dáin's Company", .pick ["Bear Cub", "Well-Worn Spatula"]]
    fun r => [inHand r "Well-Worn Spatula" == 1, onTop r 1 == ["Stab"], inLibrary r "Dwarven Mauler" == 1, !r.has "Dáin's Company" .lifelink],
  p "Dáin's Company with another Dwarf" { field := ["Dáin's Company", "Dwarven Mauler"] } [.attack ["Dáin's Company"], .wait .endCombat] fun r => [r.life 0 == 22],
  p "Duskwatch Hunter" { field := ["Bear Cub"], hand := ["Duskwatch Hunter"], theirs := ["Serra Angel"], theirHand := ["Dragon Fodder"] } [.cast "Duskwatch Hunter", .pick ["Bear Cub"], .wait .endStep, .wait .endCombat]
    (fun r => [r.pt "Bear Cub" == some (3, 3), !canBlock r "Goblin" "Duskwatch Hunter", canBlock r "Serra Angel" "Duskwatch Hunter"]) [.wait .main1 true, .cast "Dragon Fodder"]]

private def second : List Test := [
  p "Dwalin, Weaponmaster" { field := ["Bear Cub", "Well-Worn Spatula", "Ragged Short Spear"], hand := ["Dwalin, Weaponmaster"], theirs := ["Crude Bent Blade"] }
    [.use "Well-Worn Spatula", .pick ["Bear Cub"], .resolve, .cast "Dwalin, Weaponmaster"]
    fun r => [r.pt "Bear Cub" == some (4, 3), r.counters "Ragged Short Spear" .hone == 1, r.counters "Crude Bent Blade" .hone == 0, r.has "Dwalin, Weaponmaster" .firstStrike],
  p "Dwalin attacks" { field := ["Dwalin, Weaponmaster", "Well-Worn Spatula"] } [.use "Well-Worn Spatula", .pick ["Dwalin, Weaponmaster"], .resolve, .attack ["Dwalin, Weaponmaster"], .wait .endCombat] fun r => [r.life 1 == 16],
  p "Eagle's Rescue" { field := ["Bear Cub"], hand := ["Eagle's Rescue"] } [.cast "Eagle's Rescue", .pick ["Bear Cub"]] fun r => [r.pt "Bear Cub" == some (4, 4), r.has "Bear Cub" .flying],
  p "Eagle's Rescue comes back" { field := ["Bear Cub", "Llanowar Elves"], yard := ["Eagle's Rescue"] } [.use "Eagle's Rescue", .pick ["Bear Cub", "Llanowar Elves"]] fun r => [r.pt "Llanowar Elves" == some (3, 3), on r "Eagle's Rescue" "Llanowar Elves"],
  p "Fearsome Goblin Pair" { field := ["Fearsome Goblin Pair"], hand := ["Stab"] } [.cast "Stab", .pick ["Fearsome Goblin Pair"]] fun r => [r.pt "Goblin Army" == some (4, 4)],
  p "Goblin Plate Mail" { hand := ["Goblin Plate Mail"] } [.cast "Goblin Plate Mail"] fun r => [r.pt "Goblin Army" == some (2, 1), r.has "Goblin Army" .menace, on r "Goblin Plate Mail" "Goblin Army"],
  p "Goblin Plate Mail moves" { field := ["Goblin Plate Mail", "Bear Cub"] } [.use "Goblin Plate Mail", .pick ["Bear Cub"]] fun r => [r.pt "Bear Cub" == some (3, 2), tappedLands r == 4],
  p "The Great Goblin" { field := ["The Great Goblin"], hand := ["Tidings of War"] } [.cast "Tidings of War", .pick ["player 1"]] fun r => [r.life 1 == 18],
  p "The Great Goblin and another creature" { field := ["The Great Goblin", "Bear Cub"], hand := ["Moment of Glory"] } [.cast "Moment of Glory", .pick ["Bear Cub"]] fun r => [r.life 1 == 20, r.pt "Bear Cub" == some (3, 3)],
  p "The Great Goblin and a death" { field := ["The Great Goblin", "Swab Goblin"], hand := ["Stab"], library := ["Boltwave"] } [.cast "Stab", .pick ["Swab Goblin"], .resolve, .cast "Boltwave"] fun r => [r.life 1 == 17],
  p "Large Bear" { hand := ["Large Bear"] } [.cast "Large Bear", .resolve, .attack ["Large Bear"], .wait .endCombat] fun r => [r.life 1 == 15, r.has "Large Bear" .reach, r.has "Large Bear" .trample],
  p "Mirkwood Nurturer" { field := ["Bear Cub"], hand := ["Mirkwood Nurturer"] } [.cast "Mirkwood Nurturer", .pick ["Bear Cub"]] fun r => [inHand r "Bear Cub" == 1, r.pt "Mirkwood Nurturer" == some (4, 3)],
  p "Mirkwood Nurturer without a target" { field := ["Bear Cub"], hand := ["Mirkwood Nurturer"] } [.cast "Mirkwood Nurturer", .pick []] fun r => [onField r "Bear Cub" == 1, r.pt "Mirkwood Nurturer" == some (3, 2)],
  p "Nori, Teller of Tales" { field := ["Nori, Teller of Tales", "Bear Cub"], theirs := ["Bear Cub"] } [.attack ["Nori, Teller of Tales", "Bear Cub"], .pick ["Bear Cub"], .wait .endCombat]
    (fun r => [yours r "Bear Cub" == 1, theirs r "Bear Cub" == 0, r.life 1 == 18]) [.block [("Bear Cub", "Bear Cub")]],
  p "Patient Instructor" { hand := ["Patient Instructor"], library := ["Opt"] } [.cast "Patient Instructor"] fun r => [onField r "Human Soldier" == 1, r.has "Patient Instructor" .vigilance],
  p "Silvan Reveler" { hand := ["Silvan Reveler"], library := ["Forest"] } [.cast "Silvan Reveler"] fun r => [landCount r == 16, tappedLands r == 5, yard r "Forest" == 0],
  p "Silvan Reveler and a nonland card" { hand := ["Silvan Reveler"], library := ["Opt"] } [.cast "Silvan Reveler"] fun r => [landCount r == 15, yard r "Opt" == 1],
  p "Silvan Reveler in the graveyard" { hand := ["Forest"], yard := ["Silvan Reveler"] } [.play "Forest", .yes] fun r => [inHand r "Silvan Reveler" == 1, tappedLands r == 3],
  p "Silvan Reveler stays in the graveyard" { hand := ["Forest"], yard := ["Silvan Reveler"] } [.play "Forest", .no] fun r => [yard r "Silvan Reveler" == 1, tappedLands r == 0],
  p "Smaug, Wicked Worm" { hand := ["Smaug, Wicked Worm"], theirs := ["Thrór's Map", "Key to the Side-Door", "Bear Cub"] } [.cast "Smaug, Wicked Worm"]
    fun r => [yours r "Treasure" == 2, r.tapped "Treasure", r.has "Smaug, Wicked Worm" .flying, r.handSize 0 == 0],
  p "Smaug, Wicked Worm, and a Treasure spent" { field := "Smaug, Wicked Worm" :: only ["Mountain"] 3, hand := ["Dori, Bearer of Friends", "Opt"], noLands := true } [.cast "Dori, Bearer of Friends", .resolve, .cast "Opt"]
    fun r => [r.life 0 == 19, r.handSize 0 == 2, onField r "Treasure" == 0],
  p "Thorin Oakenshield" { field := ["Thorin Oakenshield", "Bear Cub"] ++ tale, theirHand := ["Hero's Downfall", "Disenchant"] } []
    (fun r => [onField r "Bear Cub" == 1, yard r "Thrór's Map" == 1, tappedLands r 1 == 6]) [.cast "Hero's Downfall", .pick ["Bear Cub"], .no, .resolve, .cast "Disenchant", .pick ["Thrór's Map"], .yes],
  p "Thorin Oakenshield without a story" { field := ["Thorin Oakenshield", "Bear Cub"] } [] fun r => [!r.has "Bear Cub" .ward, r.has "Thorin Oakenshield" .trample],
  p "Thranduil, Sindarin Liege" { field := ["Thranduil, Sindarin Liege", "Llanowar Elves"], hand := ["Forest"] } [.play "Forest"]
    fun r => [r.pt "Elf" == some (2, 2), r.pt "Llanowar Elves" == some (2, 2), r.pt "Thranduil, Sindarin Liege" == some (2, 3)],
  p "Silvan Rally" { hand := ["Thranduil, Sindarin Liege"], library := ["Forest", "Opt", "Island", "Swamp", "Stab"] }
    [.cast "Thranduil, Sindarin Liege" 1, .pick ["Forest", "Opt", "Island", "Swamp"], .yes, .pick ["Forest"], .yes, .pick ["Swamp"], .resolve]
    fun r => [inHand r "Forest" == 1, inHand r "Swamp" == 1, yard r "Island" == 1, yard r "Opt" == 1, away r "Silvan Rally"],
  p "Silvan Rally without lands" { hand := ["Thranduil, Sindarin Liege"], library := ["Bear Cub", "Opt", "Stab", "Opt"] } [.cast "Thranduil, Sindarin Liege" 1, .resolve] fun r => [r.handSize 0 == 0, yardSize r 0 == 4],
  p "Thranduil, the Elvenking" { field := ["Thranduil, the Elvenking"], yard := ["Guardian of the Halls", "Dwarven Provisioner"] } [.use "Thranduil, the Elvenking"]
    fun r => [r.pt "Thranduil, the Elvenking" == some (8, 9), tappedLands r == 7],
  p "Thranduil, the Elvenking, and another noble Elf" { field := ["Thranduil, the Elvenking"], hand := ["Elrond, Moon-Reader", "Bear Cub"] } [.cast "Bear Cub", .resolve, .cast "Elrond, Moon-Reader"] fun r => [r.handSize 0 == 1, yardSize r 0 == 1],
  p "Thranduil's Company" { field := ["Thranduil's Company", "Llanowar Elves"], hand := ["Forest", "Island"] } [.play "Forest", .pick ["Llanowar Elves"], .resolve, .play "Island", .pick ["Llanowar Elves"]]
    fun r => [landCount r == 17, r.pt "Llanowar Elves" == some (5, 5), r.has "Llanowar Elves" .vigilance],
  p "Thranduil's Company alone" { field := ["Thranduil's Company"], hand := ["Forest", "Island"] } [.play "Forest", .pick ["Thranduil's Company"], .resolve, .play "Island", .pick ["Thranduil's Company"]] fun r => [r.game.turn == 7, r.pt "Thranduil's Company" == some (7, 8)],
  p "Tom, Bert, and William" { field := ["Tom, Bert, and William", "Serra Angel"], library := ["Opt"] } [.use "Tom, Bert, and William", .pick ["Serra Angel"], .pick ["Opt"]] fun r => [r.handSize 0 == 3, yard r "Opt" == 1, yard r "Serra Angel" == 1],
  p "Tom, Bert, and William turn to stone" { field := ["Tom, Bert, and William"], hand := ["Bilbo's Deadly Slice", "Disenchant"] } [.cast "Bilbo's Deadly Slice", .pick ["Tom, Bert, and William"]]
    fun r => [isType r "Tom, Bert, and William" .artifact, !isType r "Tom, Bert, and William" .creature],
  p "Tom, Bert, and William die for good" { field := ["Tom, Bert, and William"], hand := ["Bilbo's Deadly Slice", "Disenchant"] }
    [.cast "Bilbo's Deadly Slice", .pick ["Tom, Bert, and William"], .resolve, .cast "Disenchant", .pick ["Tom, Bert, and William"]] fun r => [yard r "Tom, Bert, and William" == 1]]

def gold : List Test := first ++ second

end MTG.Test.HOB
