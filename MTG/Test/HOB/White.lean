import MTG.Test.HOB.Common

/-! # Scenarios for The Hobbit: white cards -/

namespace MTG.Test.HOB
open MTG.Cards

private def first : List Test := [
  p "Belladonna Took" { field := ["Belladonna Took"], hand := ["Dragon Fodder"] } [.cast "Dragon Fodder"]
    fun r => [r.life 0 == 21, r.handSize 0 == 1, r.pt "Belladonna Took" == some (2, 2)],
  p "Belladonna Took and a third token" { field := ["Belladonna Took", "Bear Cub"], hand := ["Release the Dogs"] } [.cast "Release the Dogs"]
    fun r => [r.life 0 == 21, r.handSize 0 == 1, r.pt "Belladonna Took" == some (3, 3), r.pt "Bear Cub" == some (3, 3), r.pt "Dog" == some (2, 2)],
  p "Belladonna Took counts tokens only" { field := ["Belladonna Took"], hand := ["Bear Cub"] } [.cast "Bear Cub"] fun r => [r.life 0 == 20],
  p "Bilbo's Gambit without a gift" { hand := ["Opt", "Bilbo's Gambit"] } [.cast "Opt", .cast "Bilbo's Gambit", .no, .pick ["Opt"], .resolve, .cast "Opt"]
    fun r => [yard r "Opt" == 1, onField r "Treasure" == 0, yard r "Bilbo's Gambit" == 1],
  p "Bilbo's Gambit with a gift" { hand := ["Opt", "Bilbo's Gambit"] } [.cast "Opt", .cast "Bilbo's Gambit", .yes, .pick ["Opt"], .resolve, .cast "Opt"]
    fun r => [theirs r "Treasure" == 1, yours r "Treasure" == 0, r.game.turn == 6],
  p "Bofur, Reliable Guardian" { field := ["Bofur, Reliable Guardian"] } [.attack ["Bofur, Reliable Guardian"], .wait .endCombat] fun r => [r.life 0 == 21, r.life 1 == 19],
  p "Concerted Care, then Bofur" { field := ["Bear Cub"], hand := ["Bofur, Reliable Guardian"] } [.cast "Bofur, Reliable Guardian" 1, .pick ["Bear Cub"], .resolve]
    fun r => [r.has "Bear Cub" .hexproof, r.has "Bear Cub" .indestructible, away r "Concerted Care"],
  p "Bofur after the adventure" { field := ["Key to the Side-Door"], hand := ["Bofur, Reliable Guardian"] }
    [.cast "Bofur, Reliable Guardian" 1, .pick ["Key to the Side-Door"], .resolve, .cast "Bofur, Reliable Guardian"]
    fun r => [r.has "Key to the Side-Door" .hexproof, onField r "Bofur, Reliable Guardian" == 1, !away r "Concerted Care", tappedLands r == 3],
  p "Celebrate the Mountain-king" { hand := ["Celebrate the Mountain-king"], library := ["Opt"], theirs := ["Bear Cub"] } [.cast "Celebrate the Mountain-king", .pick ["Bear Cub"]]
    fun r => [exiled r "Bear Cub" == 1, onField r "Human Soldier" == 1, yard r "Opt" == 1],
  p "Celebrate the Mountain-king leaves" { hand := ["Celebrate the Mountain-king", "Disenchant"], theirs := ["Bear Cub"] }
    [.cast "Celebrate the Mountain-king", .pick ["Bear Cub"], .pick ["Wastes"], .resolve, .cast "Disenchant", .pick ["Celebrate the Mountain-king"]]
    fun r => [theirs r "Bear Cub" == 1, onField r "Human Soldier" == 0],
  p "Dáin, Lord of the Iron Hills" { field := "Dáin, Lord of the Iron Hills" :: tale, theirs := ["Bear Cub", "Savannah Lions"] } [.wait .endStep, .wait .endCombat]
    (fun r => [r.life 0 == 16, tappedLands r 1 == 2, hasStory r, r.has "Dáin, Lord of the Iron Hills" .vigilance])
    [.wait .main1 true, .attack ["Bear Cub", "Savannah Lions"]],
  p "Dáin and an opponent without mana" { field := "Dáin, Lord of the Iron Hills" :: tale, theirs := ["Bear Cub"], noLands := true } [.wait .endStep, .wait .endCombat]
    (fun r => [r.life 0 == 20, !r.tapped "Bear Cub"]) [.wait .main1 true, .attack ["Bear Cub"]],
  p "Dáin without a story" { field := ["Dáin, Lord of the Iron Hills"], theirs := ["Bear Cub"] } [.wait .endStep, .wait .endCombat]
    (fun r => [r.life 0 == 18, tappedLands r 1 == 0, !hasStory r]) [.wait .main1 true, .attack ["Bear Cub"]],
  p "Dwarven Provisioner" { field := ["Dwarven Provisioner", "Bear Cub"], theirs := ["Savannah Lions"] } [.use "Dwarven Provisioner"]
    fun r => [r.pt "Dwarven Provisioner" == some (3, 3), r.pt "Bear Cub" == some (3, 3), r.pt "Savannah Lions" == some (2, 1), tappedLands r == 4],
  p "Dwarven Shortsword" { hand := ["Dwarven Shortsword"] } [.cast "Dwarven Shortsword"] fun r => [r.pt "Dwarf" == some (3, 4), on r "Dwarven Shortsword" "Dwarf"],
  p "Dwarven Shortsword changes hands" { field := ["Bear Cub"], hand := ["Dwarven Shortsword"] } [.cast "Dwarven Shortsword", .resolve, .use "Dwarven Shortsword", .pick ["Bear Cub"]]
    fun r => [r.pt "Dwarf" == some (2, 2), r.pt "Bear Cub" == some (3, 4), tappedLands r == 6],
  p "Eagle of the Great Shelf" { field := ["Eagle of the Great Shelf", "Bear Cub", "Savannah Lions"], theirs := ["Bear Cub"] } [.attack ["Eagle of the Great Shelf"], .wait .endCombat]
    fun r => [r.pt "Eagle of the Great Shelf" == some (4, 7), r.life 1 == 16],
  p "The Eagles Are Coming!" { field := ["Bear Cub", "Savannah Lions"], hand := ["The Eagles Are Coming!"] } [.cast "The Eagles Are Coming!", .no, .pick ["Bear Cub"], .wait .upkeep]
    fun r => [inHand r "Bear Cub" == 1, yours r "Bird Soldier" == 1, r.pt "Bird Soldier" == some (4, 4), r.has "Bird Soldier" .flying, r.game.turn == 6],
  p "The Eagles Are Coming! kicked" { field := ["Bear Cub", "Savannah Lions"], hand := ["The Eagles Are Coming!"], theirs := ["Serra Angel"] }
    [.cast "The Eagles Are Coming!", .yes, .pick ["Bear Cub", "Savannah Lions"], .wait .upkeep]
    fun r => [r.handSize 0 == 2, yours r "Bird Soldier" == 2, onField r "Serra Angel" == 1],
  p "Esgaroth Garrison" { field := ["Bear Cub"], hand := ["Esgaroth Garrison"], library := ["Opt"] } [.cast "Esgaroth Garrison"]
    fun r => [r.pt "Esgaroth Garrison" == some (3, 5), onField r "Human Soldier" == 1],
  p "Fíli the Pathfinder" { hand := ["Fíli the Pathfinder", "Dwarven Provisioner"] } [.cast "Fíli the Pathfinder", .resolve, .cast "Dwarven Provisioner"]
    fun r => [yours r "Dwarf" == 2, r.pt "Fíli the Pathfinder" == some (2, 2)],
  p "Fíli with a story" { field := tale ++ ["Bear Cub"], hand := ["Fíli the Pathfinder"] } [.cast "Fíli the Pathfinder"]
    fun r => [r.pt "Dwarf" == some (3, 3), r.pt "Fíli the Pathfinder" == some (3, 3), r.pt "Bear Cub" == some (3, 3)],
  p "Gleaming Splendor" { field := ["Gleaming Splendor"], theirHand := ["Opt"] } [.wait .endStep, .wait .endCombat] (fun r => [yours r "Treasure" == 1])
    [.wait .main1 true, .cast "Opt"],
  p "Gleaming Splendor and a single card" { field := ["Gleaming Splendor"], hand := ["Quick Study"] } [.cast "Quick Study", .wait .endStep, .wait .endCombat] fun r => [onField r "Treasure" == 0],
  p "Gleaming Splendor activated" { field := ["Gleaming Splendor"] } [.use "Gleaming Splendor", .pick ["player 0", "player 1"]]
    fun r => [r.handSize 0 == 1, r.handSize 1 == 1, onField r "Treasure" == 0]]

private def second : List Test := [
  p "Iron Hills Blacksmith" { field := ["Iron Hills Blacksmith"] } [.attack ["Iron Hills Blacksmith"], .wait .endCombat] fun r => [r.life 1 == 18],
  p "Iron Hills Blacksmith's Axe" { field := ["Bear Cub"], hand := ["Iron Hills Blacksmith"] } [.cast "Iron Hills Blacksmith", .resolve, .use "Axe", .pick ["Bear Cub"]]
    fun r => [r.pt "Bear Cub" == some (3, 2), on r "Axe" "Bear Cub", tappedLands r == 4],
  p "Kíli the Resourceful equips" { field := ["Kíli the Resourceful", "Bear Cub", "Ragged Short Spear"] ++ tale }
    [.use "Ragged Short Spear", .yes, .pick ["Bear Cub"], .resolve, .use "Ragged Short Spear", .pick ["Kíli the Resourceful"]]
    fun r => [on r "Ragged Short Spear" "Kíli the Resourceful", tappedLands r == 3],
  p "Kíli without a story" { field := ["Kíli the Resourceful", "Bear Cub", "Ragged Short Spear"] } [.use "Ragged Short Spear", .pick ["Bear Cub"], .resolve]
    fun r => [on r "Ragged Short Spear" "Bear Cub", tappedLands r == 3],
  p "Kíli draws once" { field := ["Kíli the Resourceful"], hand := ["Bear Cub", "Dwarven Provisioner", "Well-Worn Spatula"] }
    [.cast "Bear Cub", .resolve, .cast "Dwarven Provisioner", .resolve, .cast "Well-Worn Spatula"] fun r => [r.handSize 0 == 1, inHand r "Wastes" == 1],
  p "Kíli and an Equipment" { field := ["Kíli the Resourceful"], hand := ["Well-Worn Spatula", "Key to the Side-Door"] } [.cast "Key to the Side-Door", .resolve, .cast "Well-Worn Spatula"]
    fun r => [r.handSize 0 == 1],
  p "Lake-town Lookout" { field := ["Lake-town Lookout"], hand := ["Stab"], library := ["Opt"] } [.cast "Stab", .pick ["Lake-town Lookout"]] fun r => [onField r "Human Soldier" == 1, yard r "Opt" == 1],
  p "Lake-town Toymaker" { field := ["Lake-town Toymaker", "Bear Cub"], hand := ["Quick Study"] } [.cast "Quick Study", .wait .beginCombat, .pick ["Bear Cub"], .resolve]
    fun r => [r.pt "Bear Cub" == some (5, 2), r.has "Bear Cub" .firstStrike, r.pt "Lake-town Toymaker" == some (3, 4)],
  p "Lake-town Toymaker after one card" { field := ["Lake-town Toymaker", "Bear Cub"], hand := ["Opt"] } [.cast "Opt", .wait .endCombat] fun r => [r.pt "Bear Cub" == some (2, 2)],
  p "Magnificent End, tapped" { field := ["Bear Cub"], hand := ["Magnificent End"] } [.attack ["Bear Cub"], .wait .main2, .cast "Magnificent End", .pick ["Bear Cub"]]
    fun r => [yard r "Bear Cub" == 1, tappedLands r == 2],
  p "Magnificent End, untapped" { hand := ["Magnificent End"], theirs := ["Serra Angel"] } [.cast "Magnificent End", .pick ["Serra Angel"]] fun r => [yard r "Serra Angel" == 1, tappedLands r == 5],
  p "Moment of Glory" { field := ["Bear Cub", "Savannah Lions"], hand := ["Moment of Glory"] } [.cast "Moment of Glory", .pick ["Bear Cub"], .resolve]
    fun r => [r.pt "Bear Cub" == some (3, 3), r.pt "Savannah Lions" == some (2, 1), yard r "Moment of Glory" == 1],
  p "Moment of Glory from the graveyard" { field := ["Bear Cub", "Savannah Lions"], yard := ["Moment of Glory"], theirs := ["Serra Angel"] } [.cast "Moment of Glory", .pick ["Bear Cub"]]
    fun r => [r.pt "Bear Cub" == some (3, 3), r.pt "Savannah Lions" == some (3, 2), r.pt "Serra Angel" == some (4, 4), exiled r "Moment of Glory" == 1, tappedLands r == 5],
  p "The Mountain-king's Return I" { hand := ["The Mountain-king's Return"], library := ["Opt"] } [.cast "The Mountain-king's Return"]
    fun r => [onField r "Human Soldier" == 1, r.counters "The Mountain-king's Return" .lore == 1],
  p "The Mountain-king's Return II" { field := ["The Mountain-king's Return"], yard := ["Bear Cub", "Serra Angel"] } (nextMain ++ [.pick ["Serra Angel", "Bear Cub"]])
    (fun r => [onField r "Bear Cub" == 1, yard r "Serra Angel" == 1]) (fix := withCounters "The Mountain-king's Return" .lore 1),
  p "The Mountain-king's Return III" { field := ["The Mountain-king's Return", "Bear Cub"] } (nextMain ++ [.pick ["Bear Cub"]])
    (fun r => [r.pt "Bear Cub" == some (3, 3), yard r "The Mountain-king's Return" == 1]) (fix := withCounters "The Mountain-king's Return" .lore 2),
  p "Ori, Keeper of Songs" { field := "Ori, Keeper of Songs" :: tale } [.attack ["Ori, Keeper of Songs"], .wait .endCombat] fun r => [r.life 1 == 16, !r.tapped "Ori, Keeper of Songs"],
  p "Ori without a story" { field := ["Ori, Keeper of Songs", "Thrór's Map"] } [.attack ["Ori, Keeper of Songs"], .wait .endCombat] fun r => [r.life 1 == 17, r.tapped "Ori, Keeper of Songs"],
  p "The Queen of Dale" { field := ["The Queen of Dale"], library := ["Opt", "Opt"], theirHand := ["Opt", "Think Twice"] } [] (fun r => [onField r "Human Soldier" == 1, yardOf r "Opt" 0 == 1])
    [.cast "Opt", .resolve, .cast "Think Twice"],
  p "The Queen of Dale and creatures" { field := ["The Queen of Dale"], library := ["Opt", "Opt"], theirHand := ["Bear Cub", "Boltwave"] } [.wait .endStep, .wait .endCombat]
    (fun r => [onField r "Human Soldier" == 1, onField r "Bear Cub" == 1]) [.wait .main1 true, .cast "Bear Cub", .resolve, .cast "Boltwave"],
  p "Roads Go Ever, Ever On I" { hand := ["Roads Go Ever, Ever On"], library := ["Forest", "Plains", "Plains"] } [.cast "Roads Go Ever, Ever On", .pick ["Plains", "Plains"]]
    fun r => [exiled r "Plains" == 2, r.life 0 == 22, inLibrary r "Forest" == 1],
  p "Roads Go Ever, Ever On II and III" { hand := ["Roads Go Ever, Ever On"], library := ["Opt", "Plains", "Plains"] }
    ([.cast "Roads Go Ever, Ever On", .pick ["Plains", "Plains"], .resolve] ++ nextMain ++ [.pick ["Plains"], .resolve] ++ nextMain) fun r => [exiled r "Plains" == 0, inHand r "Plains" == 2],
  p "Roads Go Ever, Ever On IV" { field := ["Roads Go Ever, Ever On", "Bear Cub", "Savannah Lions"] }
    (nextMain ++ [.resolve, .attack ["Bear Cub", "Savannah Lions"], .pick ["Bear Cub"], .wait .endCombat])
    (fun r => [r.pt "Bear Cub" == some (5, 5), r.life 1 == 13, yard r "Roads Go Ever, Ever On" == 1]) (fix := withCounters "Roads Go Ever, Ever On" .lore 3),
  p "Settle the Wreckage" { field := ["Savannah Lions"], hand := ["Settle the Wreckage"], theirs := ["Bear Cub", "Bear Cub", "Serra Angel"] }
    [.wait .endStep, .wait .declareAttackers, .cast "Settle the Wreckage", .pick ["player 1"], .wait .endCombat]
    (fun r => [exiled r "Bear Cub" == 2, onField r "Serra Angel" == 1, onField r "Savannah Lions" == 1, landCount r 1 == 17, r.life 0 == 20, tappedLands r 1 == 2])
    [.wait .main1 true, .attack ["Bear Cub", "Bear Cub"], .yes, .pick ["Wastes", "Wastes"]],
  p "Stone by Sunlight, destroy" { hand := ["Stone by Sunlight"], theirs := ["Serra Angel", "Bear Cub"] } [.cast "Stone by Sunlight", .pick ["mode 0"], .pick ["Bear Cub", "Serra Angel"]]
    fun r => [yard r "Serra Angel" == 1, onField r "Bear Cub" == 1],
  p "Stone by Sunlight, artifact" { field := ["Bear Cub"], hand := ["Stone by Sunlight", "Disenchant"] }
    [.cast "Stone by Sunlight", .pick ["mode 1"], .pick ["Bear Cub"], .resolve, .cast "Disenchant", .pick ["Bear Cub"]]
    fun r => [isType r "Bear Cub" .artifact, isType r "Bear Cub" .creature, r.has "Bear Cub" .indestructible, yard r "Disenchant" == 1],
  p "Thorin's Last Stand, creatures" { field := ["Bear Cub"], hand := ["Thorin's Last Stand"], theirs := ["Savannah Lions"] } [.cast "Thorin's Last Stand", .pick ["mode 0"]]
    fun r => [r.pt "Bear Cub" == some (4, 3), r.pt "Savannah Lions" == some (2, 1), r.life 0 == 20],
  p "Thorin's Last Stand, artifact" { hand := ["Thorin's Last Stand"], theirs := ["Thrór's Map"] } [.cast "Thorin's Last Stand", .pick ["mode 1"], .pick ["Thrór's Map"]]
    fun r => [yard r "Thrór's Map" == 1, r.life 0 == 22],
  p "An Unexpected Party" { field := ["Bear Cub", "Savannah Lions"], hand := ["An Unexpected Party"], theirs := ["Bear Cub"] } [.cast "An Unexpected Party", .pick ["Bear"]]
    fun r => [r.pt "Bear Cub" == some (4, 4), r.pt "Savannah Lions" == some (2, 1), (r.named .battlefield "Bear Cub").length == 2],
  p "At the Door" { hand := ["An Unexpected Party"] } [.cast "An Unexpected Party" 1, .num 2, .resolve] fun r => [yours r "Dwarf" == 2, r.pt "Dwarf" == some (2, 2), tappedLands r == 5, away r "At the Door"],
  p "At the Door, then the party" { hand := ["An Unexpected Party"] } [.cast "An Unexpected Party" 1, .num 1, .resolve, .cast "An Unexpected Party", .pick ["Dwarf"]]
    fun r => [r.pt "Dwarf" == some (4, 4), tappedLands r == 8, !away r "At the Door"],
  p "Velvetwing Butterflies" { field := ["Velvetwing Butterflies"], theirs := ["Bear Cub", "Serra Angel"] } [.attack ["Velvetwing Butterflies"], .wait .endCombat]
    fun r => [r.life 1 == 18, !canBlock r "Bear Cub" "Velvetwing Butterflies", canBlock r "Serra Angel" "Velvetwing Butterflies"],
  p "Gaze in Wonder" { hand := ["Velvetwing Butterflies"], theirs := ["Bear Cub", "Serra Angel", "Savannah Lions"] } [.cast "Velvetwing Butterflies" 1, .pick ["Bear Cub", "Serra Angel"], .resolve]
    fun r => [r.tapped "Bear Cub", r.tapped "Serra Angel", !r.tapped "Savannah Lions", away r "Gaze in Wonder"],
  p "Gaze in Wonder with one target" { hand := ["Velvetwing Butterflies"], theirs := ["Bear Cub", "Serra Angel"] } [.cast "Velvetwing Butterflies" 1, .pick ["Bear Cub"], .resolve]
    fun r => [r.tapped "Bear Cub", !r.tapped "Serra Angel"],
  p "Vow to Erebor" { field := ["Dwarven Provisioner", "Well-Worn Spatula"], hand := ["Vow to Erebor"] }
    [.attack ["Dwarven Provisioner"], .wait .main2, .cast "Vow to Erebor", .pick ["Dwarven Provisioner"], .pick ["Well-Worn Spatula"]]
    fun r => [!r.tapped "Dwarven Provisioner", r.pt "Dwarven Provisioner" == some (5, 5), on r "Well-Worn Spatula" "Dwarven Provisioner"],
  p "Vow to Erebor and no Dwarf" { field := ["Bear Cub", "Well-Worn Spatula"], hand := ["Vow to Erebor"] } [.cast "Vow to Erebor", .pick ["Bear Cub"]]
    fun r => [r.pt "Bear Cub" == some (4, 4), !on r "Well-Worn Spatula" "Bear Cub"]]

def white : List Test := first ++ second

end MTG.Test.HOB
