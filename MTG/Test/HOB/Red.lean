import MTG.Test.HOB.Common

/-! # Scenarios for The Hobbit: red cards -/

namespace MTG.Test.HOB
open MTG.Cards

private def first : List Test := [
  p "Balin, Loremaster" { hand := ["Balin, Loremaster", "Forest", "Opt"] } [.cast "Balin, Loremaster", .yes] fun r => [yardSize r 0 == 2, inHand r "Wastes" == 2, r.life 1 == 20],
  p "Balin with a story" { field := tale, hand := ["Balin, Loremaster", "Forest", "Opt", "Bear Cub"] } [.cast "Balin, Loremaster", .yes] fun r => [yardSize r 0 == 3, r.handSize 0 == 3, r.life 1 == 17],
  p "Balin, declined, and another Dwarf" { field := ["Balin, Loremaster"], hand := ["Dwarven Mauler", "Opt"] } [.cast "Dwarven Mauler", .no] fun r => [inHand r "Opt" == 1, r.handSize 0 == 1, r.life 1 == 20],
  p "Bombur, Gentle Dreamer" { field := ["Bombur, Gentle Dreamer"] } ([.attack ["Bombur, Gentle Dreamer"]] ++ nextMain) fun r => [r.tapped "Bombur, Gentle Dreamer", r.life 1 == 15],
  p "Bombur with a story" { field := "Bombur, Gentle Dreamer" :: tale } ([.attack ["Bombur, Gentle Dreamer"]] ++ nextMain) fun r => [!r.tapped "Bombur, Gentle Dreamer", r.life 1 == 15],
  p "Bothersome Noisemaker" { field := ["Bothersome Noisemaker"], hand := ["Opt", "Bear Cub"] } [.cast "Opt", .resolve, .cast "Bear Cub"] fun r => [r.pt "Goblin Army" == some (1, 1)],
  p "Burn, Burn, Tree and Fern I" { hand := ["Burn, Burn, Tree and Fern"], theirs := ["Serra Angel"] } [.cast "Burn, Burn, Tree and Fern", .pick ["Serra Angel"]] fun r => [yard r "Serra Angel" == 1],
  p "Burn, Burn, Tree and Fern II" { field := ["Burn, Burn, Tree and Fern", "Key to the Side-Door"], theirs := ["Thrór's Map"] } (nextMain ++ [.pick ["Key to the Side-Door", "Thrór's Map"]])
    (fun r => [yard r "Thrór's Map" == 1, onField r "Key to the Side-Door" == 1]) (fix := withCounters "Burn, Burn, Tree and Fern" .lore 1),
  p "Burn, Burn, Tree and Fern III" { field := ["Burn, Burn, Tree and Fern"], hand := ["Dwarven Mauler"], noLands := true } (nextMain ++ [.resolve, .cast "Dwarven Mauler"])
    (fun r => [onField r "Dwarven Mauler" == 1]) (fix := withCounters "Burn, Burn, Tree and Fern" .lore 2),
  p "Burn, Burn, Tree and Fern IV" { field := ["Burn, Burn, Tree and Fern"] } nextMain
    (fun r => [floating r == 1, yard r "Burn, Burn, Tree and Fern" == 1]) (fix := withCounters "Burn, Burn, Tree and Fern" .lore 3),
  p "Dáin Ironfoot" { field := ["Bear Cub"], hand := ["Dáin Ironfoot"] } [.cast "Dáin Ironfoot", .pick ["Bear Cub"]] fun r => [r.pt "Bear Cub" == some (3, 2), on r "Axe" "Bear Cub"],
  p "Dáin Ironfoot attacks" { field := ["Dáin Ironfoot", "Bear Cub", "Savannah Lions", "Well-Worn Spatula"] }
    [.use "Well-Worn Spatula", .pick ["Bear Cub"], .resolve, .attack ["Dáin Ironfoot", "Bear Cub", "Savannah Lions"], .wait .endCombat]
    fun r => [r.has "Bear Cub" .doubleStrike, !r.has "Savannah Lions" .doubleStrike, r.life 1 == 11],
  p "Desert Were-Worm" { field := ["Desert Were-Worm"] } [.attack ["Desert Were-Worm"], .wait .main2] fun r => [r.pt "Desert Were-Worm" == some (6, 5), r.life 1 == 14, r.tapped "Desert Were-Worm"],
  p "Desert Were-Worm, twice" { field := "Desert Were-Worm" :: only ["Mountain"] 6, noLands := true, theirs := ["Bear Cub"] }
    [.attack ["Desert Were-Worm"], .wait .endCombat, .wait .beginCombat, .attack ["Desert Were-Worm"], .wait .main2]
    (fun r => [r.life 1 == 8, yard r "Bear Cub" == 1, r.tapped "Desert Were-Worm"]) [.block [("Bear Cub", "Desert Were-Worm")]],
  p "Desolation of Smaug" { field := ["Bear Cub", "Firespitter Whelp"], hand := ["Desolation of Smaug", "Shivan Dragon"], theirs := ["Serra Angel", "Savannah Lions"] }
    [.cast "Desolation of Smaug", .resolve, .cast "Shivan Dragon"]
    fun r => [yard r "Bear Cub" == 1, yard r "Savannah Lions" == 1, onField r "Firespitter Whelp" == 1, damageOn r "Serra Angel" == [3], onField r "Shivan Dragon" == 1, tappedLands r == 6],
  p "Desolation of Smaug's mana" { field := only ["Mountain"] 4, hand := ["Desolation of Smaug", "Bear Cub"], noLands := true } [.cast "Desolation of Smaug", .resolve, .cast "Bear Cub"]
    fun r => [inHand r "Bear Cub" == 1, floating r == 4],
  p "Dori, Bearer of Friends" { hand := ["Dori, Bearer of Friends"] } [.cast "Dori, Bearer of Friends"] fun r => [onField r "Treasure" == 1, r.has "Dori, Bearer of Friends" .trample, !r.tapped "Treasure"],
  p "Dwarven Mauler" { field := ["Dwarven Mauler", "Ragged Short Spear"] } [.use "Ragged Short Spear", .pick ["Dwarven Mauler"], .resolve] fun r => [r.pt "Dwarven Mauler" == some (4, 1), tappedLands r == 1],
  p "Dwarven Mauler and another creature" { field := ["Dwarven Mauler", "Bear Cub", "Ragged Short Spear"] } [.use "Ragged Short Spear", .pick ["Bear Cub"], .resolve] fun r => [r.pt "Bear Cub" == some (4, 2), tappedLands r == 3],
  p "Gandalf, Goblins' Bane" { field := ["Gandalf, Goblins' Bane"], hand := ["Opt", "Bear Cub"] } [.cast "Opt", .resolve, .cast "Bear Cub"] fun r => [r.pt "Gandalf, Goblins' Bane" == some (3, 4), r.life 1 == 19],
  p "Flameshape" { field := ["Elementalist Adept"], hand := ["Gandalf, Goblins' Bane"], library := ["Forest", "Opt", "Boltwave"] } [.cast "Gandalf, Goblins' Bane" 1, .resolve, .play "Forest", .cast "Opt"]
    fun r => [landCount r == 16, yard r "Opt" == 1, inHand r "Boltwave" == 1, away r "Flameshape"],
  p "Flameshape without a Wizard, then Gandalf" { hand := ["Gandalf, Goblins' Bane"], library := ["Forest", "Opt"] }
    [.cast "Gandalf, Goblins' Bane" 1, .resolve, .cast "Gandalf, Goblins' Bane", .resolve, .cast "Opt"] fun r => [yard r "Opt" == 1, r.life 1 == 19, inExile r "Forest" == 1],
  p "Flameshape without a Wizard" { hand := ["Gandalf, Goblins' Bane"], library := ["Forest", "Opt"] } [.cast "Gandalf, Goblins' Bane" 1, .resolve, .cast "Opt"] (fun r => [inExile r "Opt" == 1]) |> impossible,
  p "Gandalf, Spark Starter" { hand := ["Gandalf, Spark Starter"], theirs := ["Savannah Lions", "Bear Cub"] } [.cast "Gandalf, Spark Starter", .pick ["Bear Cub", "player 1"], .num 2]
    fun r => [yard r "Bear Cub" == 1, onField r "Savannah Lions" == 1, r.life 1 == 19, r.has "Gandalf, Spark Starter" .reach]]

private def second : List Test := [
  p "Getaway Barrel" { field := ["Getaway Barrel"], hand := ["Disenchant"], library := ["Opt", "Forest", "Serra Angel"] ++ seven ++ ["Opt", "Opt", "Opt", "Bear Cub"] }
    [.cast "Disenchant", .pick ["Getaway Barrel"]] fun r => [onField r "Serra Angel" == 1, onTop r 1 == ["Bear Cub"], inLibrary r "Opt" == 4, inLibrary r "Forest" == 8],
  p "Getaway Barrel and two creatures" { field := ["Getaway Barrel"], hand := ["Disenchant"], library := ["Bear Cub", "Serra Angel"] } [.cast "Disenchant", .pick ["Getaway Barrel"]]
    fun r => [onField r "Bear Cub" + onField r "Serra Angel" == 1, inLibrary r "Bear Cub" + inLibrary r "Serra Angel" == 1],
  p "Getaway Barrel without a creature" { field := ["Getaway Barrel"], hand := ["Disenchant"], library := List.replicate 13 "Opt" ++ ["Bear Cub"] } [.cast "Disenchant", .pick ["Getaway Barrel"]]
    fun r => [onField r "Bear Cub" == 0, onTop r 1 == ["Bear Cub"], inLibrary r "Opt" == 13],
  p "Glóin the Mighty" { field := ["Glóin the Mighty"] } nextMain fun r => [floating r == 2, r.pt "Glóin the Mighty" == some (4, 3)],
  p "Easy Pickings" { field := ["Savannah Lions"], hand := ["Glóin the Mighty"], theirs := ["Savannah Lions", "Bear Cub"] } [.cast "Glóin the Mighty" 1, .resolve]
    fun r => [yardOf r "Savannah Lions" 1 == 1, yours r "Savannah Lions" == 1, damageOn r "Bear Cub" == [1], away r "Easy Pickings"],
  p "Goblin-town Flunkies" { hand := ["Goblin-town Flunkies"] } [.cast "Goblin-town Flunkies", .resolve, .attack ["Goblin-town Flunkies"], .wait .endCombat] fun r => [r.life 1 == 19, r.pt "Goblin Army" == some (1, 1)],
  p "Gundabad Opportunist" { hand := ["Gundabad Opportunist"], library := ["Opt"] } [.cast "Gundabad Opportunist", .resolve, .cast "Opt"] fun r => [yard r "Opt" == 1, r.handSize 0 == 1],
  p "Gundabad Opportunist a turn later" { hand := ["Gundabad Opportunist"], library := ["Boltwave"] } ([.cast "Gundabad Opportunist", .resolve] ++ nextMain ++ [.cast "Boltwave"]) fun r => [r.life 1 == 17, r.game.turn == 7],
  p "Iron Hills Stalwart" { field := ["Bear Cub", "Well-Worn Spatula"], hand := ["Iron Hills Stalwart"] } [.cast "Iron Hills Stalwart", .pick ["Well-Worn Spatula"], .pick ["Bear Cub"]]
    fun r => [r.pt "Bear Cub" == some (3, 3), r.has "Iron Hills Stalwart" .reach, r.has "Iron Hills Stalwart" .trample, tappedLands r == 5],
  p "Last Light of Durin's Day" { field := ["Last Light of Durin's Day"], hand := ["Mountain"] } [.play "Mountain"] fun r => [r.counters "Last Light of Durin's Day" (.named "quest") == 1],
  p "Last Light of Durin's Day, another land" { field := ["Last Light of Durin's Day"], hand := ["Forest"] } [.play "Forest"] fun r => [r.counters "Last Light of Durin's Day" (.named "quest") == 0],
  p "Last Light of Durin's Day, library" { field := ["Last Light of Durin's Day"], hand := ["Mountain"], library := ["Bear Cub", "Shivan Dragon"] } [.play "Mountain", .pick ["library"], .pick ["Shivan Dragon"]]
    (fun r => [onField r "Shivan Dragon" == 1, yard r "Last Light of Durin's Day" == 1]) (fix := withCounters "Last Light of Durin's Day" (.named "quest") 5),
  p "Last Light of Durin's Day, hand" { field := ["Last Light of Durin's Day"], hand := ["Mountain", "Shivan Dragon"], library := ["Bear Cub"] } [.play "Mountain", .pick ["hand"], .pick ["Shivan Dragon"]]
    (fun r => [onField r "Shivan Dragon" == 1, onTop r 1 == ["Bear Cub"]]) (fix := withCounters "Last Light of Durin's Day" (.named "quest") 5),
  p "Last Light of Durin's Day, mountaincycling" { hand := ["Last Light of Durin's Day"], library := ["Forest", "Mountain"] } [.use "Last Light of Durin's Day", .pick ["Mountain"]]
    fun r => [inHand r "Mountain" == 1, yard r "Last Light of Durin's Day" == 1, tappedLands r == 2],
  p "The Misty Mountains Cold" { hand := ["The Misty Mountains Cold"] } [.cast "The Misty Mountains Cold"] fun r => [onField r "Treasure" == 1, onField r "Dragon" == 0, onField r "The Misty Mountains Cold" == 1],
  p "The Misty Mountains Cold and enough Treasures" { hand := ["Brass's Bounty", "The Misty Mountains Cold"] } [.cast "Brass's Bounty", .resolve, .cast "The Misty Mountains Cold"]
    fun r => [onField r "Treasure" == 16, r.pt "Dragon" == some (6, 6), r.has "Dragon" .flying, yard r "The Misty Mountains Cold" == 1],
  p "The Misty Mountains Cold IV" { hand := ["The Misty Mountains Cold"] } ([.cast "The Misty Mountains Cold", .resolve] ++ nextMain ++ [.resolve] ++ nextMain ++ [.resolve] ++ nextMain)
    fun r => [onField r "Treasure" == 4, onField r "Dragon" == 1, r.game.turn == 11],
  p "Misty Mountains Raider" { field := ["Misty Mountains Raider", "Bear Cub"] } [.attack ["Bear Cub"], .wait .endCombat] fun r => [r.pt "Goblin Army" == some (2, 2), r.life 1 == 18],
  p "Óin the Brave" { field := ["Óin the Brave"], hand := ["Opt"] } [.use "Óin the Brave", .pick ["Opt"]] fun r => [yard r "Opt" == 1, inHand r "Wastes" == 1, r.pt "Óin the Brave" == some (1, 3), !r.has "Óin the Brave" .haste],
  p "Óin with a story" { field := tale, hand := ["Óin the Brave"] } [.cast "Óin the Brave", .resolve, .attack ["Óin the Brave"], .wait .endCombat] fun r => [r.life 1 == 18]]

private def third : List Test := [
  p "Pinecone Strike, both" { hand := ["Iron Hills Blacksmith", "Pinecone Strike"], theirs := ["Bear Cub"] }
    [.cast "Iron Hills Blacksmith", .resolve, .cast "Pinecone Strike", .pick ["mode 0", "mode 1"], .pick ["Bear Cub"], .pick ["Axe"]] fun r => [exiled r "Bear Cub" == 1, onField r "Axe" == 0],
  p "Pinecone Strike, damage" { hand := ["Pinecone Strike"], theirs := ["Serra Angel"] } [.cast "Pinecone Strike", .pick ["mode 0"], .pick ["Serra Angel"]] fun r => [damageOn r "Serra Angel" == [3]],
  p "Pinecone Strike, artifact token" { hand := ["Iron Hills Blacksmith", "Pinecone Strike"], theirs := ["Bear Cub", "Thrór's Map"] }
    [.cast "Iron Hills Blacksmith", .resolve, .cast "Pinecone Strike", .pick ["mode 1"], .pick ["Thrór's Map", "Axe"]] fun r => [onField r "Bear Cub" == 1, onField r "Axe" == 0, onField r "Thrór's Map" == 1],
  p "Ragged Short Spear" { field := ["Bear Cub"], hand := ["Ragged Short Spear", "Forest"] } [.cast "Ragged Short Spear", .yes, .resolve, .use "Ragged Short Spear", .pick ["Bear Cub"]]
    fun r => [yard r "Forest" == 1, r.handSize 0 == 2, r.pt "Bear Cub" == some (4, 2), tappedLands r == 5],
  p "Ragged Short Spear, declined" { hand := ["Ragged Short Spear", "Forest"] } [.cast "Ragged Short Spear", .no] fun r => [inHand r "Forest" == 1, r.handSize 0 == 1],
  p "Ragged Short Spear, empty hand" { hand := ["Ragged Short Spear"] } [.cast "Ragged Short Spear"] fun r => [r.handSize 0 == 0],
  p "Smaug, the Great Calamity" { field := ["Smaug, the Great Calamity"], theirs := ["Bear Cub"] } [.attack ["Smaug, the Great Calamity"], .wait .endCombat]
    fun r => [r.life 1 == 15, !canBlock r "Bear Cub" "Smaug, the Great Calamity"],
  p "Spew Flame" { hand := ["Smaug, the Great Calamity"], theirs := ["Serra Angel"] } [.cast "Smaug, the Great Calamity" 1, .pick ["Serra Angel"], .resolve] fun r => [yard r "Serra Angel" == 1, away r "Spew Flame"],
  p "Spew Flame, then Smaug" { hand := ["Smaug, the Great Calamity"], theirs := ["Serra Angel"] } [.cast "Smaug, the Great Calamity" 1, .pick ["Serra Angel"], .resolve, .cast "Smaug, the Great Calamity"]
    fun r => [onField r "Smaug, the Great Calamity" == 1, tappedLands r == 12],
  p "Smaug the Magnificent" { field := ["Smaug the Magnificent"] } ([.wait .endStep, .wait .upkeep true, .resolve, .attack ["Smaug the Magnificent"], .pick ["player 1"], .wait .endCombat])
    fun r => [onField r "Treasure" == 1, r.life 1 == 15, r.game.turn == 7],
  p "Smaug the Magnificent hurries" { hand := ["Smaug the Magnificent"] } [.cast "Smaug the Magnificent", .resolve, .attack ["Smaug the Magnificent"], .pick ["player 1"], .wait .endCombat] fun r => [r.life 1 == 16],
  p "Smaug's Fury" { field := ["Bear Cub"], hand := ["Smaug's Fury"] } [.cast "Smaug's Fury", .pick ["Bear Cub"]] fun r => [r.pt "Bear Cub" == some (5, 2), r.has "Bear Cub" .reach, r.has "Bear Cub" .firstStrike],
  p "Snowslope Hunter" { field := ["Snowslope Hunter", "Bear Cub"], library := ["Opt"] } [.use "Snowslope Hunter", .pick ["Bear Cub"], .resolve, .cast "Opt"] fun r => [yard r "Bear Cub" == 1, yard r "Opt" == 1],
  p "Snowslope Hunter, once each turn of yours" { field := ["Snowslope Hunter", "Bear Cub", "Savannah Lions"] } [.use "Snowslope Hunter", .pick ["Bear Cub"], .resolve, .use "Snowslope Hunter", .pick ["Savannah Lions"]]
    fun r => [yard r "Savannah Lions" == 1, r.game.turn == 7],
  p "Stone-Giant of High Pass" { field := ["Stone-Giant of High Pass"] } [.attack ["Stone-Giant of High Pass"], .wait .main2, .use "Stone-Giant of High Pass", .pick ["player 1"]]
    fun r => [r.life 1 == 9, onField r "Stone Boulder" == 0, tappedLands r == 3],
  p "Stone-Giant enters" { hand := ["Stone-Giant of High Pass"] } [.cast "Stone-Giant of High Pass"] fun r => [r.pt "Stone Boulder" == some (3, 1), r.has "Stone Boulder" .defender, isType r "Stone Boulder" .artifact],
  p "Thorin, Mountain-king" { field := ["Bear Cub", "Well-Worn Spatula", "Ragged Short Spear"], hand := ["Thorin, Mountain-king"], theirs := ["Serra Angel"] }
    [.cast "Thorin, Mountain-king", .pick ["Well-Worn Spatula", "Ragged Short Spear"], .pick ["Bear Cub"], .pick ["Serra Angel"]]
    fun r => [r.pt "Bear Cub" == some (5, 3), yard r "Serra Angel" == 1, r.has "Thorin, Mountain-king" .trample],
  p "Thorin, Mountain-king, no Equipment" { field := ["Bear Cub", "Well-Worn Spatula"], hand := ["Thorin, Mountain-king"], theirs := ["Savannah Lions"] } [.cast "Thorin, Mountain-king", .pick [], .pick ["Bear Cub"], .resolve]
    fun r => [r.pt "Bear Cub" == some (2, 2), damageOn r "Savannah Lions" == [0]],
  p "Thorin, Mountain-king, and an Equipment that was there already" { field := ["Bear Cub", "Well-Worn Spatula"], hand := ["Thorin, Mountain-king"], theirs := ["Serra Angel"] }
    [.use "Well-Worn Spatula", .pick ["Bear Cub"], .resolve, .cast "Thorin, Mountain-king", .pick ["Well-Worn Spatula"], .pick ["Bear Cub"]]
    fun r => [r.pt "Bear Cub" == some (3, 3), damageOn r "Serra Angel" == [0]],
  p "Tidings of War" { hand := ["Tidings of War"] } [.cast "Tidings of War", .resolve, .cast "Tidings of War"] fun r => [r.pt "Goblin Army" == some (4, 4), exiled r "Tidings of War" == 1, tappedLands r == 5]]

def red : List Test := first ++ second ++ third

end MTG.Test.HOB
