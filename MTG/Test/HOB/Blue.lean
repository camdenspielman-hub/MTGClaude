import MTG.Test.HOB.Common

/-! # Scenarios for The Hobbit: blue cards -/

namespace MTG.Test.HOB
open MTG.Cards

private def first : List Test := [
  p "Bilbo, Luckwearer" { field := ["Bilbo, Luckwearer"], library := ["Opt"], theirs := ["Bear Cub"] } [.attack ["Bilbo, Luckwearer"], .wait .endCombat]
    fun r => [r.life 1 == 19, yard r "Opt" == 1, r.handSize 0 == 0, !canBlock r "Bear Cub" "Bilbo, Luckwearer"],
  p "Burglar's Plot" { field := ["Bear Cub"], hand := ["Bilbo, Luckwearer"], theirs := ["Serra Angel"] } [.cast "Bilbo, Luckwearer" 1, .pick ["Bear Cub"], .pick ["Serra Angel"], .resolve]
    fun r => [yours r "Serra Angel" == 1, theirs r "Bear Cub" == 1, away r "Burglar's Plot"],
  p "Burglar's Plot needs a shared type" { field := ["Key to the Side-Door"], hand := ["Bilbo, Luckwearer"], theirs := ["Serra Angel", "Thrór's Map"] }
    [.cast "Bilbo, Luckwearer" 1, .pick ["Key to the Side-Door"], .pick ["Serra Angel", "Thrór's Map"], .resolve]
    fun r => [yours r "Thrór's Map" == 1, theirs r "Key to the Side-Door" == 1, theirs r "Serra Angel" == 1],
  p "Bilbo, Thief in the Night" { field := ["Bilbo, Thief in the Night"], yard := ["Quick Study", "Bear Cub"] } [.attack ["Bilbo, Thief in the Night"], .pick ["Quick Study"], .wait .endCombat]
    fun r => [r.handSize 0 == 2, exiled r "Quick Study" == 1, tappedLands r == 2, r.life 1 == 18],
  p "Bilbo, Thief in the Night, and an artifact" { field := ["Bilbo, Thief in the Night"], yard := ["Bear Cub", "Well-Worn Spatula"] }
    [.attack ["Bilbo, Thief in the Night"], .pick ["Bear Cub", "Well-Worn Spatula"], .wait .endCombat]
    fun r => [onField r "Well-Worn Spatula" == 1, tappedLands r == 0, r.life 0 == 22, yard r "Bear Cub" == 1],
  p "Bilbo, Thief in the Night, and a spell from hand" { field := ["Bilbo, Thief in the Night"], hand := ["Quick Study"] } [.cast "Quick Study"] fun r => [tappedLands r == 3],
  p "Bilbo Baggins, Burglar" { hand := ["Bilbo Baggins, Burglar"] } [.cast "Bilbo Baggins, Burglar"] fun r => [r.handSize 0 == 1, r.pt "Bilbo Baggins, Burglar" == some (2, 1)],
  p "Take a Glance, then Bilbo Baggins" { hand := ["Bilbo Baggins, Burglar"], library := ["Forest", "Bear Cub", "Opt"] }
    [.cast "Bilbo Baggins, Burglar" 1, .pick ["Forest"], .resolve, .cast "Bilbo Baggins, Burglar"]
    fun r => [inHand r "Bear Cub" == 1, onTop r 1 == ["Opt"], onField r "Bilbo Baggins, Burglar" == 1, inLibrary r "Forest" == 1, !away r "Take a Glance"],
  p "Confusticate and Bebother, unpaid" { hand := ["Bear Cub", "Confusticate and Bebother"] } [.cast "Bear Cub", .cast "Confusticate and Bebother", .pick ["mode 0"], .pick ["Bear Cub"], .no]
    fun r => [yard r "Bear Cub" == 1],
  p "Confusticate and Bebother, paid" { hand := ["Bear Cub", "Confusticate and Bebother"] } [.cast "Bear Cub", .cast "Confusticate and Bebother", .pick ["mode 0"], .pick ["Bear Cub"], .yes]
    fun r => [onField r "Bear Cub" == 1, tappedLands r == 9],
  p "Confusticate and Bebother, cards" { hand := ["Confusticate and Bebother"], library := ["Opt", "Forest"] } [.cast "Confusticate and Bebother", .pick ["mode 1"], .pick ["Forest"]]
    fun r => [inHand r "Opt" == 1, yard r "Forest" == 1],
  p "Elrond, Moon-Reader draws once" { field := ["Elrond, Moon-Reader", "Dwarven Provisioner"] } [.use "Dwarven Provisioner", .resolve, .use "Dwarven Provisioner"]
    fun r => [r.handSize 0 == 1, r.pt "Elrond, Moon-Reader" == some (5, 5)],
  p "Elrond and an artifact" { field := ["Elrond, Moon-Reader", "Thrór's Map"], library := ["Opt"] } [.use "Thrór's Map"] fun r => [r.handSize 0 == 0, yard r "Opt" == 1],
  p "Elrond, Moon-Reader exiles" { field := ["Elrond, Moon-Reader", "Bear Cub", "Thrór's Map"], library := ["Opt", "Opt"] } [.use "Elrond, Moon-Reader", .pick ["Bear Cub", "Thrór's Map"], .resolve]
    (fun r => [exiled r "Bear Cub" == 1, exiled r "Thrór's Map" == 1, r.handSize 0 == 1]) (fix := withCounters "Bear Cub" .p1p1 1),
  p "Elrond, Moon-Reader gives back" { field := ["Elrond, Moon-Reader", "Bear Cub"] } [.use "Elrond, Moon-Reader", .pick ["Bear Cub"], .wait .endStep]
    (fun r => [r.pt "Bear Cub" == some (2, 2), yours r "Bear Cub" == 1, r.game.turn == 5]) (fix := withCounters "Bear Cub" .p1p1 1),
  p "Elven Raft-Steerer taps" { field := ["Elven Raft-Steerer"], hand := ["Forest"], theirs := ["Serra Angel"] } [.play "Forest", .pick ["mode 0"], .pick ["Serra Angel"]] fun r => [r.tapped "Serra Angel"],
  p "Elven Raft-Steerer untaps" { field := ["Elven Raft-Steerer", "Bear Cub"], hand := ["Forest"] } [.attack ["Bear Cub"], .wait .main2, .play "Forest", .pick ["mode 1"], .pick ["Bear Cub"]]
    fun r => [!r.tapped "Bear Cub", r.life 1 == 18],
  p "Elvenking's Harper" { field := ["Elvenking's Harper", "Bear Cub"], theirs := ["Serra Angel"] } [.use "Elvenking's Harper", .pick ["Bear Cub"], .resolve]
    fun r => [!canBlock r "Serra Angel" "Bear Cub", canBlock r "Serra Angel" "Elvenking's Harper", tappedLands r == 5],
  p "Enchanted River's Grasp" { hand := ["Enchanted River's Grasp"], theirs := ["Serra Angel"] } [.cast "Enchanted River's Grasp", .pick ["Serra Angel"], .wait .endStep, .wait .draw]
    (fun r => [r.tapped "Serra Angel", r.pt "Serra Angel" == some (4, 4), !r.has "Serra Angel" .flying, r.counters "Serra Angel" .p1p1 == 0, r.game.active == 1])
    (fix := withCounters "Serra Angel" .p1p1 2),
  p "Fateful Discovery" { field := ["Fateful Discovery"], hand := ["Key to the Side-Door", "Bear Cub"] } [.cast "Bear Cub", .resolve, .cast "Key to the Side-Door"] fun r => [r.handSize 0 == 1],
  p "Fateful Discovery and an opponent's artifact" { field := ["Fateful Discovery"], theirHand := ["Key to the Side-Door"] } [.wait .endStep, .wait .endCombat]
    (fun r => [r.handSize 0 == 0, theirs r "Key to the Side-Door" == 1]) [.wait .main1 true, .cast "Key to the Side-Door"],
  p "Fateful Discovery counts each artifact" { field := ["Fateful Discovery"], hand := ["Iron Hills Blacksmith", "Key to the Side-Door"] } [.cast "Iron Hills Blacksmith", .resolve, .cast "Key to the Side-Door"]
    fun r => [r.handSize 0 == 2],
  p "Gandalf, Wandering Wizard" { field := ["Gandalf, Wandering Wizard"] } [.use "Gandalf, Wandering Wizard"] fun r => [onField r "Gandalf, Wandering Wizard" == 0, r.handSize 0 == 3, tappedLands r == 6],
  p "Gandalf, Wandering Wizard, ward" { field := ["Gandalf, Wandering Wizard"], theirHand := ["Hero's Downfall"] } [] (fun r => [onField r "Gandalf, Wandering Wizard" == 1, yard r "Hero's Downfall" == 1])
    [.cast "Hero's Downfall", .pick ["Gandalf, Wandering Wizard"], .no],
  p "Great Gilded Boat" { field := ["Great Gilded Boat", "Bear Cub"], library := ["Opt"] } [.use "Great Gilded Boat", .pick ["Bear Cub"], .resolve, .attack ["Great Gilded Boat"], .wait .endCombat]
    fun r => [r.life 1 == 16, r.tapped "Bear Cub", onField r "Human Soldier" == 1],
  p "Lakeshore Apothecary" { field := ["Lakeshore Apothecary"], hand := ["Quick Study", "Opt"] } [.cast "Quick Study", .resolve, .cast "Opt"] fun r => [r.pt "Lakeshore Apothecary" == some (2, 3), r.has "Lakeshore Apothecary" .vigilance],
  p "Lakeshore Apothecary and one card" { field := ["Lakeshore Apothecary"], hand := ["Opt"] } [.cast "Opt"] fun r => [r.pt "Lakeshore Apothecary" == some (1, 2)],
  p "Lake-town Mariners" { field := ["Lake-town Mariners"], theirHand := ["Hero's Downfall"] } [.attack ["Lake-town Mariners"], .wait .main2]
    (fun r => [yard r "Lake-town Mariners" == 1, tappedLands r 1 == 5, r.life 1 == 14]) [.wait .main2, .cast "Hero's Downfall", .pick ["Lake-town Mariners"], .yes],
  p "Gone Fishing" { field := ["Bear Cub"], hand := ["Lake-town Mariners"] } [.cast "Lake-town Mariners" 1, .pick ["Bear Cub", "Forest"], .resolve]
    (fun r => [r.pt "Bear Cub" == some (2, 2), landCount r == 15, away r "Gone Fishing", exiled r "Bear Cub" == 0]) (fix := withCounters "Bear Cub" .p1p1 1),
  p "Long Lake Nuisance" { hand := ["Long Lake Nuisance"], library := ["Opt"] } [.cast "Long Lake Nuisance"] fun r => [onField r "Human Soldier" == 1, r.has "Long Lake Nuisance" .flying],
  p "Long Lake Nuisance and a land" { hand := ["Long Lake Nuisance"], library := ["Forest"] } [.cast "Long Lake Nuisance"] fun r => [onField r "Human Soldier" == 0, yard r "Forest" == 1]]

private def second : List Test := [
  p "The Lord of the Eagles" { field := ["Serra Angel", "Bear Cub"], hand := ["The Lord of the Eagles"], theirs := ["Serra Angel"] } [.wait .upkeep, .cast "The Lord of the Eagles"]
    fun r => [tappedLands r == 5, r.pt "The Lord of the Eagles" == some (8, 8), r.has "The Lord of the Eagles" .flying, r.game.turn == 6],
  p "Master's Councillors" { field := ["Master's Councillors"], yard := seven, theirYard := seven } [] fun r => [r.pt "Master's Councillors" == some (5, 3), r.has "Master's Councillors" .vigilance],
  p "Master's Councillors with six cards" { field := ["Master's Councillors"], yard := seven.drop 1, theirYard := seven } [] fun r => [r.pt "Master's Councillors" == some (3, 3)],
  p "Master's Councillors mill" { field := ["Master's Councillors"], hand := ["Quick Study"], theirYard := seven.drop 3 } [.cast "Quick Study", .pick ["player 1"]]
    fun r => [yardSize r 1 == 7, r.pt "Master's Councillors" == some (3, 3)],
  p "Mirkwood Meditator" { field := ["Mirkwood Meditator"], hand := ["Forest"] } [.play "Forest", .yes] fun r => [r.pt "Mirkwood Meditator" == some (4, 2)],
  p "Mirkwood Meditator stays" { field := ["Mirkwood Meditator"], hand := ["Forest"] } [.play "Forest", .no] fun r => [r.pt "Mirkwood Meditator" == some (2, 4)],
  p "Most Decrepit Old Bird" { field := ["Most Decrepit Old Bird"], yard := seven } [] fun r => [r.pt "Most Decrepit Old Bird" == some (2, 2), r.has "Most Decrepit Old Bird" .flying],
  p "Most Decrepit Old Bird, below the threshold" { field := ["Most Decrepit Old Bird"], yard := seven.drop 1, theirYard := seven } [] fun r => [r.pt "Most Decrepit Old Bird" == some (1, 1)],
  p "Speak Secrets" { hand := ["Most Decrepit Old Bird"], library := ["Bear Cub", "Opt", "Forest", "Boltwave", "Stab"] } [.cast "Most Decrepit Old Bird" 1, .pick ["Bear Cub", "Opt", "Forest", "Boltwave"], .pick ["Bear Cub", "Boltwave"], .resolve]
    fun r => [inHand r "Boltwave" == 1, yard r "Opt" == 1, yard r "Bear Cub" == 1, inLibrary r "Stab" == 1, away r "Speak Secrets"],
  p "Old Fat Spider Can't See Me I" { field := ["Bear Cub"], hand := ["Old Fat Spider Can't See Me", "Disenchant"] } [.cast "Old Fat Spider Can't See Me", .pick ["Bear Cub"], .wait .endStep, .wait .upkeep]
    fun r => [r.has "Bear Cub" .hexproof],
  p "Old Fat Spider Can't See Me, gone" { field := ["Bear Cub"], hand := ["Old Fat Spider Can't See Me", "Disenchant"] }
    [.cast "Old Fat Spider Can't See Me", .pick ["Bear Cub"], .resolve, .cast "Disenchant", .pick ["Old Fat Spider Can't See Me"]] fun r => [!r.has "Bear Cub" .hexproof],
  p "Old Fat Spider Can't See Me II" { field := ["Old Fat Spider Can't See Me"], theirs := ["Serra Angel", "Bear Cub"] } (nextMain ++ [.pick ["Serra Angel"], .wait .endStep, .wait .endCombat])
    (fun r => [r.life 0 == 18, r.game.turn == 8]) [.wait .endStep, .wait .upkeep true, .wait .endStep, .wait .main1 true, .attack ["Serra Angel", "Bear Cub"]]
    (fix := withCounters "Old Fat Spider Can't See Me" .lore 1),
  p "Old Fat Spider Can't See Me III and IV" { field := ["Old Fat Spider Can't See Me"] } (nextMain ++ [.resolve] ++ nextMain)
    (fun r => [r.handSize 0 == 4, yard r "Old Fat Spider Can't See Me" == 1]) (fix := withCounters "Old Fat Spider Can't See Me" .lore 2),
  p "Plunder the Trollshaws" { hand := ["Plunder the Trollshaws"] } [.cast "Plunder the Trollshaws"] fun r => [r.handSize 0 == 1, yard r "Plunder the Trollshaws" == 1],
  p "Plunder the Trollshaws from the graveyard" { yard := ["Plunder the Trollshaws"] } [.cast "Plunder the Trollshaws"] fun r => [r.handSize 0 == 2, exiled r "Plunder the Trollshaws" == 1, tappedLands r == 4],
  p "Ravenhill Flock" { field := ["Ravenhill Flock"], hand := ["Quick Study"] } [.cast "Quick Study"] fun r => [r.pt "Ravenhill Flock" == some (3, 4), r.has "Ravenhill Flock" .flying],
  p "Riddles in the Dark" { hand := ["Riddles in the Dark"], library := ["Bear Cub", "Opt", "Forest", "Stab", "Boltwave"] } [.cast "Riddles in the Dark", .pick ["Bear Cub", "Opt"]]
    fun r => [r.handSize 0 == 2, yardSize r 0 == 3, onTop r 1 == ["Boltwave"]],
  p "Riddles in the Dark, the other pile" { hand := ["Riddles in the Dark"], library := ["Bear Cub", "Opt", "Forest", "Stab", "Boltwave"] } [.cast "Riddles in the Dark", .pick ["Bear Cub", "Opt", "Forest"]]
    (fun r => [r.handSize 0 == 1, inHand r "Stab" == 1, yardSize r 0 == 4]) [.pick ["face-up pile"]],
  p "Roll-Roll-Roll-Roll" { field := ["Bear Cub"], hand := ["Roll-Roll-Roll-Roll"] } [.cast "Roll-Roll-Roll-Roll", .pick ["Bear Cub"], .resolve] (fun r => [exiled r "Bear Cub" == 1]) (fix := withCounters "Bear Cub" .p1p1 1),
  p "Roll-Roll-Roll-Roll gives back" { field := ["Bear Cub"], hand := ["Roll-Roll-Roll-Roll"] } [.cast "Roll-Roll-Roll-Roll", .pick ["Bear Cub"], .wait .endStep]
    (fun r => [r.pt "Bear Cub" == some (2, 2)]) (fix := withCounters "Bear Cub" .p1p1 1),
  p "Roll-Roll-Roll-Roll IV" { field := ["Roll-Roll-Roll-Roll"] } (nextMain ++ [.pick ["Forest"], .resolve]) (fun r => [landCount r == 14, exiled r "Forest" == 1, yard r "Roll-Roll-Roll-Roll" == 1])
    (fix := withCounters "Roll-Roll-Roll-Roll" .lore 3),
  p "Sound the Trumpets" { hand := ["Bear Cub", "Sound the Trumpets"], library := ["Opt"] } [.cast "Bear Cub", .cast "Sound the Trumpets", .pick ["Bear Cub"]] fun r => [yard r "Bear Cub" == 1, onField r "Human Soldier" == 1],
  p "Sound the Trumpets and a bigger spell" { hand := ["Little Bear", "Sound the Trumpets"], library := ["Opt"] } [.cast "Little Bear", .cast "Sound the Trumpets", .pick ["Little Bear"]]
    fun r => [yard r "Little Bear" == 1, onField r "Human Soldier" == 0, r.handSize 0 == 0],
  p "Thranduil's Decree" { hand := ["Serra Angel", "Thranduil's Decree"] } [.cast "Serra Angel", .cast "Thranduil's Decree", .pick ["Serra Angel"], .resolve, .cast "Serra Angel"]
    fun r => [onField r "Serra Angel" == 1, tappedLands r == 11],
  p "Thranduil's Decree and an instant" { hand := ["Opt", "Thranduil's Decree"] } [.cast "Opt", .cast "Thranduil's Decree", .pick ["Opt"]] fun r => [yard r "Opt" == 1, exiled r "Opt" == 0],
  p "Uncover the Moon-Letters" { field := ["Uncover the Moon-Letters"], hand := ["Dragon Fodder"], library := ["Opt", "Forest", "Boltwave"] } [.cast "Dragon Fodder", .yes, .pick ["Opt", "Forest"]]
    fun r => [yard r "Opt" == 1, yard r "Forest" == 1, r.handSize 0 == 0, inLibrary r "Boltwave" == 1, onField r "Goblin" == 2],
  p "Uncover the Moon-Letters, declined" { field := ["Uncover the Moon-Letters"], hand := ["Dragon Fodder", "Opt"] } [.cast "Dragon Fodder", .no] fun r => [r.handSize 0 == 1],
  p "Uncover the Moon-Letters without mana" { field := ["Uncover the Moon-Letters"], hand := ["Key to the Side-Door", "Thranduil's Decree", "Opt", "Opt", "Forest"] }
    [.cast "Key to the Side-Door", .cast "Thranduil's Decree", .pick ["Key to the Side-Door"], .no, .no, .resolve, .cast "Key to the Side-Door", .yes, .pick ["Opt", "Opt"]]
    fun r => [onField r "Key to the Side-Door" == 1, r.handSize 0 == 1, yard r "Opt" == 2, tappedLands r == 7],
  p "Uncover the Moon-Letters and a creature" { field := ["Uncover the Moon-Letters"], hand := ["Bear Cub"] } [.cast "Bear Cub"] fun r => [r.handSize 0 == 0],
  p "Uneasy Partings" { hand := ["Uneasy Partings"], theirs := ["Bear Cub"] } [.cast "Uneasy Partings", .pick ["Bear Cub"]] (fun r => [inLibrary r "Bear Cub" == 1, onTop r 1 1 == ["Wastes"], tappedLands r == 4]) [.pick ["bottom"]],
  p "Uneasy Partings and an attacker" { hand := ["Uneasy Partings"], theirs := ["Bear Cub"] } [.wait .endStep, .wait .declareAttackers, .cast "Uneasy Partings", .pick ["Bear Cub"], .wait .endCombat]
    (fun r => [onTop r 1 1 == ["Bear Cub"], tappedLands r == 3]) [.wait .main1 true, .attack ["Bear Cub"], .pick ["top"]],
  p "Wizard's Staff" { field := ["Wizard's Staff", "Mystic Archaeologist"], hand := ["Opt"] } [.use "Wizard's Staff", .pick ["Mystic Archaeologist"], .resolve, .cast "Opt"]
    fun r => [r.has "Mystic Archaeologist" .prowess, r.pt "Mystic Archaeologist" == some (4, 3), tappedLands r == 2],
  p "Wizard's Staff on a Bear" { field := ["Wizard's Staff", "Bear Cub"] } [.use "Wizard's Staff", .pick ["Bear Cub"], .resolve] fun r => [on r "Wizard's Staff" "Bear Cub", tappedLands r == 3]]

def blue : List Test := first ++ second

end MTG.Test.HOB
