import MTG.Test.MSH.Common

/-! # Scenarios for Marvel Super Heroes: multicolored cards -/

namespace MTG.Test.MSH
open MTG.Cards

private def gold1 : List Test := [
  p "Abomination, Terrifying Titan" { hand := ["Abomination, Terrifying Titan"], theirs := ["Serra Angel"] } [.cast "Abomination, Terrifying Titan", .resolve, .use "Abomination, Terrifying Titan", .pick ["Serra Angel"]]
    fun r => [yard r "Serra Angel" == 1, r.pt "Abomination, Terrifying Titan" == some (5, 5), damageOn r "Abomination, Terrifying Titan" == [4], tappedLands r == 7, r.has "Abomination, Terrifying Titan" .trample],
  p "Abomination without a fight" { field := ["Abomination, Terrifying Titan"], theirs := ["Bear Cub"] } [.use "Abomination, Terrifying Titan", .pick []] fun r => [onField r "Bear Cub" == 1, r.pt "Abomination, Terrifying Titan" == some (5, 5)],
  p "Absorbing Man" { field := ["Absorbing Man"], theirs := ["Phyrexian Arena"] } (nextMain ++ [.pick ["Phyrexian Arena"], .resolve, .wait .endStep, .wait .upkeep])
    fun r => [r.pt "Absorbing Man" == some (4, 4), isType r "Absorbing Man" .enchantment, isType r "Absorbing Man" .creature, r.has "Absorbing Man" .vigilance, hasType r "Absorbing Man" .villain, r.game.turn == 8],
  p "Absorbing Man for one round" { field := ["Absorbing Man"], theirs := ["Phyrexian Arena"] } (nextMain ++ [.pick ["Phyrexian Arena"], .resolve] ++ nextMain ++ [.pick [], .resolve]) fun r => [!isType r "Absorbing Man" .enchantment, r.game.turn == 9, r.handSize 0 == 2],
  p "Absorbing Man and an artifact" { field := ["Absorbing Man", "Futurist Forge"] } (nextMain ++ [.pick ["Futurist Forge"], .resolve, .use "Absorbing Man"]) fun r => [yard r "Absorbing Man" == 1, onField r "Futurist Forge" == 1, r.handSize 0 == 3],
  p "Alien Invasion" { field := ["Alien Invasion"] } [.wait .beginCombat, .resolve, .attack ["Alien"], .wait .endCombat] (fun r => [r.life 1 == 17, r.pt "Alien" == some (3, 3), r.counters "Alien Invasion" (.named "invasion") == 3]) (fix := withCounters "Alien Invasion" (.named "invasion") 2),
  p "Ant-Man, Colony Commander" { field := ["Ant-Man, Colony Commander", "Bear Cub"], hand := ["Snakeskin Veil"] }
    [.attack ["Ant-Man, Colony Commander"], .yes, .pick ["Bear Cub"], .wait .main2, .cast "Snakeskin Veil", .pick ["Bear Cub"]] fun r => [onField r "Insect" == 1, r.pt "Bear Cub" == some (4, 4), r.life 1 == 18, tappedLands r == 2],
  p "Ant-Man, Colony Commander, not paid" { field := ["Ant-Man, Colony Commander"] } [.attack ["Ant-Man, Colony Commander"], .no, .wait .main2] fun r => [onField r "Insect" == 0, r.life 1 == 18],
  p "Ares, God of War" { field := ["Ares, God of War", "Savannah Lions"], theirs := ["Aegis Turtle", "Serra Angel"] } [.attack ["Ares, God of War", "Savannah Lions"], .wait .main2]
    (fun r => [inHand r "Savannah Lions" == 1, r.life 1 == 16]) [.block [("Serra Angel", "Savannah Lions")]],
  p "Ares and a creature that isn't attacking" { field := ["Ares, God of War", "Bear Cub"], hand := ["Stab"] } [.attack ["Ares, God of War"], .cast "Stab", .pick ["Bear Cub"], .wait .main2] fun r => [yard r "Bear Cub" == 1, r.life 1 == 16],
  p "Armor Wars" { field := ["Goldvein Pick", "Aerial Doombot"], hand := ["Armor Wars"] } [.cast "Armor Wars", .yes] fun r => [r.handSize 0 == 2, r.handSize 1 == 1],
  p "Armor Wars, no cards" { field := ["Goldvein Pick", "Aerial Doombot"], hand := ["Armor Wars"] } [.cast "Armor Wars", .no] fun r => [r.handSize 0 == 0, r.handSize 1 == 0],
  p "Armor Wars, the later chapters" { hand := ["Armor Wars", "Kree Sentinel"] } ([.cast "Armor Wars", .no] ++ nextMain ++ [.resolve, .cast "Kree Sentinel", .wait .endCombat])
    fun r => [tappedLands r == 4, onField r "Kree Sentinel" == 1, r.life 1 == 20],
  p "Armor Wars, the last chapter" { field := ["Goldvein Pick", "Kree Sentinel"], hand := ["Armor Wars"] } ([.cast "Armor Wars", .no] ++ nextMain ++ nextMain ++ [.resolve]) fun r => [r.life 1 == 15, yard r "Armor Wars" == 1, r.game.turn == 9],
  p "The Astonishing Ant-Man" { field := ["The Astonishing Ant-Man"], hand := ["Quick Study"] } [.cast "Quick Study", .resolve, .resolve, .use "The Astonishing Ant-Man", .num 2]
    fun r => [onField r "Insect" == 2, r.pt "The Astonishing Ant-Man" == some (1, 1), r.tapped "The Astonishing Ant-Man"],
  p "The Astonishing Ant-Man keeps a counter" { field := ["The Astonishing Ant-Man"], hand := ["Quick Study"] } [.cast "Quick Study", .resolve, .resolve, .use "The Astonishing Ant-Man", .num 1]
    fun r => [onField r "Insect" == 1, r.pt "The Astonishing Ant-Man" == some (2, 2)],
  p "Avengers: Under Siege" { field := ["Bear Cub"], hand := ["Avengers: Under Siege"], theirs := ["Agents of HYDRA", "Savannah Lions"] } ([.cast "Avengers: Under Siege"] ++ nextMain ++ [.resolve])
    fun r => [onField r "Villain" == 2, yard r "Bear Cub" == 1, onField r "Agents of HYDRA" == 1, yard r "Savannah Lions" == 1, r.life 1 == 18],
  p "Avengers: Under Siege, the last chapter" { hand := ["Avengers: Under Siege"] } ([.cast "Avengers: Under Siege"] ++ nextMain ++ nextMain ++ [.resolve]) fun r => [onField r "Villain" == 2, onField r "Treasure" == 2, r.life 0 == 20, r.life 1 == 18],
  p "Beast, Erudite Aerialist" { field := ["Beast, Erudite Aerialist"], hand := ["Snakeskin Veil"] } [.cast "Snakeskin Veil", .pick ["Beast, Erudite Aerialist"], .resolve, .attack ["Beast, Erudite Aerialist"], .wait .endCombat]
    fun r => [r.has "Beast, Erudite Aerialist" .flying, r.life 1 == 16, r.handSize 0 == 1],
  p "Beast on the next turn" { field := ["Beast, Erudite Aerialist"], hand := ["Snakeskin Veil"] } [.cast "Snakeskin Veil", .pick ["Beast, Erudite Aerialist"], .wait .endStep, .wait .upkeep] fun r => [!r.has "Beast, Erudite Aerialist" .flying],
  p "Black Panther, Vanguard" { field := ["Black Panther, Vanguard"], hand := ["Speed, Young Avenger", "Quicksilver, Brash Blur"] } [.cast "Speed, Young Avenger", .pick ["mode 0"], .resolve, .cast "Quicksilver, Brash Blur", .pick ["mode 1"]]
    fun r => [r.pt "Soldier" == some (2, 2), r.pt "Black Panther, Vanguard" == some (5, 5), r.pt "Quicksilver, Brash Blur" == some (2, 2)],
  p "Black Panther, Vanguard and a token" { field := ["Black Panther, Vanguard", "Pet Avengers"] } [.use "Pet Avengers"] fun r => [onField r "Hero" == 1, onField r "Soldier" == 0, r.pt "Hero" == some (3, 2)],
  p "Black Widow, Double Agent" { field := ["Black Widow, Double Agent", "Bear Cub"] } [.attack ["Bear Cub"], .wait .endCombat] fun r => [r.has "Bear Cub" .firstStrike, r.has "Bear Cub" .menace, r.has "Black Widow, Double Agent" .deathtouch],
  p "Black Widow, Double Agent, two attackers" { field := ["Black Widow, Double Agent", "Bear Cub"] } [.attack ["Bear Cub", "Black Widow, Double Agent"], .wait .endCombat] fun r => [!r.has "Bear Cub" .firstStrike, r.life 1 == 15],
  p "Bullseye, Death Dealer" { hand := ["Bullseye, Death Dealer", "Opt", "Forest"] } [.cast "Bullseye, Death Dealer", .yes, .pick ["mode 1"], .pick ["player 1"]] fun r => [r.life 1 == 18, yard r "Opt" == 1, inHand r "Forest" == 1],
  p "Bullseye, the ability" { field := ["Bullseye, Death Dealer", "Goldvein Pick"], theirs := ["Bear Cub"] } [.use "Bullseye, Death Dealer", .pick ["Bear Cub"]] fun r => [yard r "Bear Cub" == 1, yard r "Goldvein Pick" == 1, tappedLands r == 3],
  p "Bullseye and a land card" { field := ["Bullseye, Death Dealer"], hand := ["Forest"] } [.use "Bullseye, Death Dealer", .pick ["player 1"]] fun r => [r.life 1 == 20, inHand r "Forest" == 1],
  p "Captain America, Living Legend" { field := ["Captain America, Living Legend", "Bear Cub", "S.H.I.E.L.D. Flying Car"] } [.use "S.H.I.E.L.D. Flying Car", .pick ["Bear Cub"], .resolve, .resolve, .attack ["Bear Cub"], .wait .endCombat]
    fun r => [r.tapped "Bear Cub", r.life 1 == 18],
  p "Captain America, Living Legend, the first time" { field := ["Captain America, Living Legend", "Bear Cub"] } [.attack ["Bear Cub", "Captain America, Living Legend"], .wait .endCombat] fun r => [!r.tapped "Bear Cub", !r.tapped "Captain America, Living Legend", r.life 1 == 15],
  p "Cloak and Dagger, Entwined, a card" { hand := ["Cloak and Dagger, Entwined"], theirs := ["Bear Cub"], theirHand := ["Opt", "Forest"] } [.cast "Cloak and Dagger, Entwined", .pick ["player 1"], .pick ["Bear Cub"], .yes, .pick ["Opt"]]
    fun r => [exiled r "Opt" == 1, onField r "Bear Cub" == 1, r.handSize 1 == 1],
  p "Cloak and Dagger, Entwined, a creature, and back" { hand := ["Cloak and Dagger, Entwined", "Unsummon"], theirs := ["Bear Cub"], theirHand := ["Opt"] }
    [.cast "Cloak and Dagger, Entwined", .pick ["player 1"], .pick ["Bear Cub"], .yes, .pick ["Bear Cub"], .resolve, .cast "Unsummon", .pick ["Cloak and Dagger, Entwined"]] fun r => [onField r "Bear Cub" == 1, inHand r "Opt" 1 == 1],
  p "The Coming of Galactus" { hand := ["The Coming of Galactus"], theirs := ["Phyrexian Arena"] } ([.cast "The Coming of Galactus", .pick ["Phyrexian Arena"]] ++ nextMain ++ nextMain ++ nextMain ++ [.resolve])
    fun r => [yard r "Phyrexian Arena" == 1, r.life 1 == 16, r.pt "Galactus" == some (16, 16), r.has "Galactus" .flying, r.has "Galactus" .trample, yard r "The Coming of Galactus" == 1, r.game.turn == 11],
  p "Galactus attacks" { field := ["The Coming of Galactus"], theirs := ["Cryptic Caves"] } (nextMain ++ [.resolve] ++ nextMain ++ [.attack ["Galactus"], .pick ["Cryptic Caves"], .wait .endCombat]) (fun r => [yard r "Cryptic Caves" == 1, r.life 1 == 4])
    (fix := withCounters "The Coming of Galactus" .lore 3)]

private def gold2 : List Test := [
  p "Daredevil, Man Without Fear" { hand := ["Daredevil, Man Without Fear"], library := ["Speed, Young Avenger"] } [.cast "Daredevil, Man Without Fear", .resolve, .attack ["Daredevil, Man Without Fear"], .yes, .wait .main2, .cast "Speed, Young Avenger"]
    fun r => [r.life 1 == 15, onField r "Speed, Young Avenger" == 1, !r.tapped "Daredevil, Man Without Fear"],
  p "Daredevil and another card" { field := ["Daredevil, Man Without Fear"], library := ["Forest"] } [.attack ["Daredevil, Man Without Fear"], .yes, .wait .main2, .play "Forest"] fun r => [r.life 1 == 17, landCount r == 16],
  p "Daredevil keeps the card" { field := ["Daredevil, Man Without Fear"], library := ["Forest"] } [.attack ["Daredevil, Man Without Fear"], .no, .wait .main2] fun r => [r.life 1 == 17, onTop r 1 == ["Forest"]],
  p "Ghost, Spectral Saboteur" { hand := ["Ghost, Spectral Saboteur"], theirs := ["Bear Cub"] } (theirMain ++ [.cast "Ghost, Spectral Saboteur"]) fun r => [r.pt "Ghost, Spectral Saboteur" == some (2, 2), !canBlock r "Bear Cub" "Ghost, Spectral Saboteur", r.game.turn == 6],
  p "Hulk, Gamma Goliath" { field := ["Hulk, Gamma Goliath", "Volcanic Villain"] } [.use "Volcanic Villain", .resolve, .use "Hulk, Gamma Goliath"]
    fun r => [r.pt "Volcanic Villain" == some (5, 4), r.pt "Hulk, Gamma Goliath" == some (11, 10), tappedLands r == 11, r.has "Hulk, Gamma Goliath" .trample],
  p "Iron Man, Master of Machines" { field := ["Iron Man, Master of Machines", "Goldvein Pick"], hand := ["Goldvein Pick"] } [.cast "Goldvein Pick", .resolve, .attack ["Iron Man, Master of Machines"], .wait .endCombat]
    fun r => [r.life 1 == 17, r.handSize 0 == 1, !r.tapped "Iron Man, Master of Machines"],
  p "Iron Man, no new artifact" { field := ["Iron Man, Master of Machines", "Goldvein Pick"] } [.attack ["Iron Man, Master of Machines"], .wait .endCombat] fun r => [r.life 1 == 18, r.handSize 0 == 0],
  p "Kang, Temporal Tyrant" { field := ["Kang, Temporal Tyrant"], hand := ["Opt"], library := ["Island", "Forest"] } [.cast "Opt", .pick [], .resolve, .attack ["Kang, Temporal Tyrant"], .pick ["Forest"], .wait .endCombat]
    fun r => [r.life 0 == 21, r.life 1 == 16, yard r "Forest" == 1, r.pt "Kang, Temporal Tyrant" == some (3, 4)],
  p "Killmonger, Scourge of Wakanda" { field := ["Bear Cub"], hand := ["Killmonger, Scourge of Wakanda"], theirs := ["Phyrexian Arena"], yard := ["Savannah Lions"] } [.cast "Killmonger, Scourge of Wakanda", .yes, .pick ["Phyrexian Arena"]]
    fun r => [yard r "Phyrexian Arena" == 1, yard r "Bear Cub" == 1, r.pt "Killmonger, Scourge of Wakanda" == some (5, 4)],
  p "Killmonger, nothing sacrificed" { field := ["Bear Cub"], hand := ["Killmonger, Scourge of Wakanda"], theirs := ["Phyrexian Arena"], yard := ["Savannah Lions"] } [.cast "Killmonger, Scourge of Wakanda", .no]
    fun r => [onField r "Phyrexian Arena" == 1, r.pt "Killmonger, Scourge of Wakanda" == some (3, 3)],
  p "King T'Challa" { field := ["King T'Challa"], hand := ["Quick Study"] } [.cast "Quick Study"] fun r => [r.handSize 0 == 3],
  p "King T'Challa and the other player's cards" { field := ["King T'Challa"], theirHand := ["Opt"] } [.wait .endStep, .wait .upkeep, .wait .main2] (fun r => [r.handSize 0 == 1, r.handSize 1 == 2]) [.wait .endStep, .wait .main1, .cast "Opt"],
  p "King T'Challa turns" { field := ["King T'Challa"] } [.use "King T'Challa", .resolve, .attack ["Black Panther, Hope Enduring"], .wait .endCombat]
    fun r => [r.life 1 == 14, r.handSize 0 == 2, r.pt "Black Panther, Hope Enduring" == some (3, 3), tappedLands r == 6],
  p "Black Panther, Hope Enduring cast, and unhurt" { hand := ["King T'Challa", "Lightning Strike"] } (theirMain ++ [.cast "King T'Challa" 1, .resolve, .cast "Lightning Strike", .pick ["Black Panther, Hope Enduring"]])
    fun r => [onField r "Black Panther, Hope Enduring" == 1, damageOn r "Black Panther, Hope Enduring" == [0], r.game.turn == 6, tappedLands r == 8],
  p "Black Panther, Hope Enduring, second draws" { field := ["King T'Challa"], hand := ["Quick Study"] } [.cast "Quick Study"] (fun r => [r.handSize 0 == 2]) (fix := turned "King T'Challa"),
  p "The Kingpin of Crime" { field := ["The Kingpin of Crime", "Aegis Turtle", "Bear Cub"] } [.attack ["Aegis Turtle", "Bear Cub"], .yes, .wait .endCombat] fun r => [r.life 0 == 18, r.life 1 == 13],
  p "The Kingpin of Crime, not paid, and extort" { field := ["The Kingpin of Crime", "Aegis Turtle"], hand := ["Opt"] } [.cast "Opt", .yes, .resolve, .attack ["Aegis Turtle"], .no, .wait .endCombat] fun r => [r.life 0 == 21, r.life 1 == 19, tappedLands r == 2],
  p "Madame Hydra" { field := ["Madame Hydra"], hand := ["Agents of HYDRA", "Bear Cub"] } [.cast "Agents of HYDRA", .resolve, .cast "Bear Cub"] fun r => [onField r "Villain" == 1, onField r "Agents of HYDRA" == 1],
  p "The Mighty Thor, Jane Foster" { field := ["The Mighty Thor, Jane Foster", "Helpful Hunter"] } [.attack ["The Mighty Thor, Jane Foster"], .pick ["Helpful Hunter"], .wait .endCombat] fun r => [r.life 1 == 17, r.tapped "Helpful Hunter", r.handSize 0 == 1],
  p "The Mighty Thor and an Equipment" { field := ["The Mighty Thor, Jane Foster"], hand := ["Goldvein Pick", "Aerial Doombot"] } [.cast "Goldvein Pick", .resolve, .cast "Aerial Doombot"] fun r => [r.handSize 0 == 1, r.has "The Mighty Thor, Jane Foster" .flying],
  p "Moon Girl and Devil Dinosaur" { field := ["Moon Girl and Devil Dinosaur"], hand := ["Goldvein Pick", "Aerial Doombot", "Opt"] } [.cast "Goldvein Pick", .resolve, .cast "Aerial Doombot", .resolve, .cast "Opt"]
    fun r => [r.pt "Moon Girl and Devil Dinosaur" == some (6, 6), r.has "Moon Girl and Devil Dinosaur" .trample, r.handSize 0 == 2],
  p "Moon Girl, one draw" { field := ["Moon Girl and Devil Dinosaur"], hand := ["Goldvein Pick", "Aerial Doombot"] } [.cast "Goldvein Pick", .resolve, .cast "Aerial Doombot"] fun r => [r.pt "Moon Girl and Devil Dinosaur" == some (2, 2), r.handSize 0 == 1],
  p "The Ruinous Wrecking Crew" { field := ["Bear Cub"], hand := ["The Ruinous Wrecking Crew", "Forest"], theirs := ["Serra Angel"] }
    [.cast "The Ruinous Wrecking Crew", .num 3, .pick ["mode 0", "mode 1", "mode 3"], .pick ["player 1"], .pick ["Bear Cub"]]
    fun r => [r.pt "The Ruinous Wrecking Crew" == some (5, 5), yard r "Forest" == 1, r.handSize 0 == 1, r.life 1 == 18, yard r "Bear Cub" == 1, yard r "Serra Angel" == 1, tappedLands r == 5],
  p "The Ruinous Wrecking Crew and a token" { hand := ["Hire a Crew", "The Ruinous Wrecking Crew"] } [.cast "Hire a Crew", .resolve, .cast "The Ruinous Wrecking Crew", .num 1, .pick ["mode 2"], .pick ["Villain"]] fun r => [onField r "Villain" == 0, r.pt "The Ruinous Wrecking Crew" == some (3, 3)],
  p "Scientist Supreme of A.I.M." { field := ["Scientist Supreme of A.I.M.", "HYDRA Assault Robot"], hand := ["Goldvein Pick"] } [.cast "Goldvein Pick", .once "HYDRA Assault Robot", .use "Scientist Supreme of A.I.M.", .pick ["HYDRA Assault Robot"]]
    fun r => [r.life 0 == 18, r.life 1 == 18],
  never <| p "Scientist Supreme and another source" { field := ["Scientist Supreme of A.I.M.", "Patriot, Shield Wielder"] } [.use "Patriot, Shield Wielder", .pick ["Scientist Supreme of A.I.M."], .use "Scientist Supreme of A.I.M."] fun r => [r.life 0 == 20],
  p "The Serpent Society, ward" { field := ["The Serpent Society"], theirHand := ["Hero's Downfall"] } [.wait .endStep] (fun r => [playerHas r 1 .poison == 5, yard r "The Serpent Society" == 1]) [.cast "Hero's Downfall", .pick ["The Serpent Society"], .yes],
  p "The Serpent Society, ward not paid" { field := ["The Serpent Society"], theirHand := ["Hero's Downfall"] } [.wait .endStep] (fun r => [playerHas r 1 .poison == 0, onField r "The Serpent Society" == 1]) [.cast "Hero's Downfall", .pick ["The Serpent Society"], .no],
  p "The Serpent Society" { field := ["The Serpent Society", "Serpent Specialist", "Bear Cub"], hand := ["Stab", "Hero's Downfall"], theirs := ["Serra Angel", "Fire Elemental"] }
    [.cast "Stab", .pick ["Serpent Specialist"], .resolve, .cast "Hero's Downfall", .pick ["Bear Cub"]] (fun r => [yard r "Serra Angel" == 1, onField r "Fire Elemental" == 1]) [.pick ["Serra Angel"]],
  p "Speedball, New Warrior" { field := ["Speedball, New Warrior", "Bear Cub"], hand := ["Giant Growth"] } [.cast "Giant Growth", .pick ["Speedball, New Warrior"], .pick ["Bear Cub"]] fun r => [r.pt "Speedball, New Warrior" == some (4, 4), r.pt "Bear Cub" == some (5, 5)],
  p "Speedball and the other player's spell" { field := ["Speedball, New Warrior"], theirs := ["Savannah Lions"], theirHand := ["Stab"] } [.pick ["Savannah Lions"], .wait .endStep]
    (fun r => [yard r "Savannah Lions" == 1, onField r "Speedball, New Warrior" == 1]) [.cast "Stab", .pick ["Speedball, New Warrior"]],
  p "Spider-Man, To the Rescue" { field := ["Bear Cub"], hand := ["Spider-Man, To the Rescue"] } (theirMain ++ [.cast "Spider-Man, To the Rescue", .yes, .pick ["Bear Cub"]])
    fun r => [r.has "Bear Cub" .indestructible, r.tapped "Spider-Man, To the Rescue", r.has "Spider-Man, To the Rescue" .reach, r.game.turn == 6],
  p "Spider-Man stays up" { field := ["Bear Cub"], hand := ["Spider-Man, To the Rescue"] } [.cast "Spider-Man, To the Rescue", .no] fun r => [!r.has "Bear Cub" .indestructible, !r.tapped "Spider-Man, To the Rescue"]]

private def gold3 : List Test := [
  p "Spider-Woman, Secret Agent" { hand := ["Spider-Woman, Secret Agent"], theirs := ["Serra Angel"] } ([.cast "Spider-Woman, Secret Agent", .pick ["Serra Angel"]] ++ theirMain) fun r => [r.tapped "Serra Angel", r.game.turn == 6],
  p "Spider-Woman leaves" { hand := ["Spider-Woman, Secret Agent", "Unsummon"], theirs := ["Serra Angel"] } ([.cast "Spider-Woman, Secret Agent", .pick ["Serra Angel"], .resolve, .cast "Unsummon", .pick ["Spider-Woman, Secret Agent"]] ++ theirMain)
    fun r => [!r.tapped "Serra Angel"],
  p "Storm, Windrider" { field := ["Storm, Windrider", "Bear Cub"], hand := ["Giant Growth"], theirs := ["Serra Angel", "Savannah Lions"] } [.cast "Giant Growth", .pick ["Savannah Lions"]]
    fun r => [!canBlock r "Serra Angel" "Bear Cub", !canBlock r "Savannah Lions" "Bear Cub", r.has "Savannah Lions" .flying, !r.has "Bear Cub" .flying],
  never <| p "Storm keeps flyers away" { field := ["Storm, Windrider"], theirs := ["Serra Angel"] } theirLate (fun r => [r.life 0 == 20]) [main, .attack ["Serra Angel"]],
  p "The Super Hero Civil War" { hand := ["The Super Hero Civil War"], theirs := ["Serra Angel", "Savannah Lions"] } ([.cast "The Super Hero Civil War", .pick ["Serra Angel"], .pick ["Savannah Lions"]] ++ nextMain ++ [.resolve, .attack ["Serra Angel", "Savannah Lions"], .wait .endCombat])
    fun r => [r.life 1 == 12, fieldOf r "Serra Angel" 0 == 1, !r.tapped "Savannah Lions", r.pt "Serra Angel" == some (5, 5)],
  p "The Super Hero Civil War, the last chapter" { hand := ["The Super Hero Civil War"], theirs := ["Serra Angel", "Bear Cub"] } ([.cast "The Super Hero Civil War", .pick ["Serra Angel"]] ++ nextMain ++ [.resolve] ++ nextMain ++ [.pick ["Serra Angel"], .pick ["Bear Cub"], .resolve])
    fun r => [fieldOf r "Serra Angel" 1 == 1, yard r "Bear Cub" == 1, yard r "The Super Hero Civil War" == 1],
  p "Taskmaster, Mercenary Mimic" { field := ["Taskmaster, Mercenary Mimic"], theirs := ["Serra Angel"] } (nextMain ++ [.pick ["Serra Angel"], .resolve])
    fun r => [r.pt "Taskmaster, Mercenary Mimic" == some (4, 4), r.has "Taskmaster, Mercenary Mimic" .flying, onField r "Serra Angel" == 1],
  -- BUG Taskmaster's creature types
  /- p "Taskmaster's creature types" { field := ["Taskmaster, Mercenary Mimic"], theirs := ["Serra Angel"] } (nextMain ++ [.pick ["Serra Angel"], .resolve])
    fun r => [hasType r "Taskmaster, Mercenary Mimic" .mercenary, hasType r "Taskmaster, Mercenary Mimic" .villain, !hasType r "Taskmaster, Mercenary Mimic" .angel], -/
  p "Taskmaster and a card in a graveyard" { field := ["Taskmaster, Mercenary Mimic"], theirYard := ["Aerial Doombot"] } (nextMain ++ [.pick ["Aerial Doombot"], .resolve])
    fun r => [r.pt "Taskmaster, Mercenary Mimic" == some (1, 1), r.has "Taskmaster, Mercenary Mimic" .flying, !isType r "Taskmaster, Mercenary Mimic" .artifact],
  p "Thanos, the Mad Titan, odd" { field := ["Thanos, the Mad Titan", "Cryptic Caves", "Bear Cub"], theirs := ["Savannah Lions", "Serra Angel", "Phyrexian Arena"] } [.use "Thanos, the Mad Titan", .pick ["odd"]]
    fun r => [yard r "Savannah Lions" == 1, yard r "Serra Angel" == 1, onField r "Bear Cub" == 1, onField r "Phyrexian Arena" == 1, r.pt "Thanos, the Mad Titan" == some (6, 6), r.has "Thanos, the Mad Titan" .lifelink],
  p "Thanos, the Mad Titan, even" { field := ["Thanos, the Mad Titan", "Cryptic Caves", "Cryptic Caves", "Cryptic Caves", "Bear Cub"], theirs := ["Savannah Lions"], hand := ["Hire a Crew"] } [.cast "Hire a Crew", .resolve, .use "Thanos, the Mad Titan", .pick ["even"]]
    -- a token without a mana cost has mana value 0
    fun r => [onField r "Savannah Lions" == 1, yard r "Bear Cub" == 1, onField r "Villain" == 0],
  p "Thor Odinson" { field := ["Thor Odinson"], hand := ["Opt"] } [.cast "Opt"] fun r => [r.pt "Thor Odinson" == some (6, 6), r.has "Thor Odinson" .flying, r.has "Thor Odinson" .vigilance],
  p "Titania, Rugged Rumbler, a card" { hand := ["Titania, Rugged Rumbler", "Opt"] } [.cast "Titania, Rugged Rumbler", .pick ["mode 0"]] fun r => [r.pt "Titania, Rugged Rumbler" == some (5, 5), yard r "Opt" == 1, tappedLands r == 3],
  p "Titania, Rugged Rumbler, mana" { hand := ["Titania, Rugged Rumbler", "Opt"] } [.cast "Titania, Rugged Rumbler", .pick ["mode 1"]] fun r => [onField r "Titania, Rugged Rumbler" == 1, inHand r "Opt" == 1, tappedLands r == 5],
  p "Titania, ward" { field := ["Titania, Rugged Rumbler"], theirHand := ["Hero's Downfall", "Opt"] } [] (fun r => [yard r "Titania, Rugged Rumbler" == 1, yard r "Opt" == 1, tappedLands r 1 == 3]) [.cast "Hero's Downfall", .pick ["Titania, Rugged Rumbler"], .yes, .pick ["mode 0"]],
  p "Titania, ward paid with mana" { field := ["Titania, Rugged Rumbler"], theirHand := ["Hero's Downfall", "Opt"] } [] (fun r => [yard r "Titania, Rugged Rumbler" == 1, inHand r "Opt" 1 == 1, tappedLands r 1 == 5]) [.cast "Hero's Downfall", .pick ["Titania, Rugged Rumbler"], .yes, .pick ["mode 1"]],
  p "U.S.Agent, John Walker" { hand := ["U.S.Agent, John Walker"] } [.cast "U.S.Agent, John Walker"] fun r => [r.pt "U.S.Agent, John Walker" == some (4, 4), onField r "Sturdy Shield" == 1],
  p "U.S.Agent's token moves on" { field := ["Bear Cub"], hand := ["U.S.Agent, John Walker"] } [.cast "U.S.Agent, John Walker", .resolve, .use "Sturdy Shield", .pick ["Bear Cub"]] fun r => [r.pt "U.S.Agent, John Walker" == some (3, 2), r.pt "Bear Cub" == some (3, 4), tappedLands r == 6],
  p "Vision Quest, the library" { hand := ["Vision Quest"], library := ["Opt", "Aerial Doombot"] } [.cast "Vision Quest", .num 4, .pick ["library, or both"], .pick ["Aerial Doombot"], .yes, .resolve, .attack ["Aerial Doombot"], .wait .endCombat]
    fun r => [r.pt "Aerial Doombot" == some (5, 5), r.life 1 == 15, tappedLands r == 6],
  p "Vision Quest, the graveyard" { hand := ["Vision Quest"], yard := ["Aerial Doombot", "Kree Sentinel"], library := ["Aerial Doombot"] } [.cast "Vision Quest", .num 1, .pick ["graveyard only"]]
    fun r => [r.pt "Aerial Doombot" == some (2, 2), !r.has "Aerial Doombot" .haste, yard r "Aerial Doombot" == 0, inLibrary r "Aerial Doombot" == 1],
  p "War Machine, Legacy of Iron" { field := ["War Machine, Legacy of Iron", "Bear Cub"] } [.wait .beginCombat, .pick ["Bear Cub"], .attack ["Bear Cub", "War Machine, Legacy of Iron"], .wait .endCombat] fun r => [r.life 1 == 16, r.pt "Bear Cub" == some (3, 2), r.has "War Machine, Legacy of Iron" .flying],
  p "Winter Soldier, Icy Assassin" { field := ["Winter Soldier, Icy Assassin", "Goldvein Pick", "Hawkeye's Bow"] } [.use "Goldvein Pick", .pick ["Winter Soldier, Icy Assassin"], .resolve, .use "Hawkeye's Bow", .pick ["Winter Soldier, Icy Assassin"]]
    fun r => [r.pt "Winter Soldier, Icy Assassin" == some (8, 3), r.has "Winter Soldier, Icy Assassin" .menace, r.has "Winter Soldier, Icy Assassin" .vigilance],
  p "Winter Soldier returns" { field := ["Goldvein Pick"], yard := ["Winter Soldier, Icy Assassin"] } [.use "Winter Soldier, Icy Assassin", .yes] fun r => [r.pt "Winter Soldier, Icy Assassin" == some (5, 3), r.counters "Winter Soldier, Icy Assassin" .finality == 1],
  p "Winter Soldier returns without an Equipment" { yard := ["Winter Soldier, Icy Assassin"] } [.use "Winter Soldier, Icy Assassin", .no] fun r => [r.pt "Winter Soldier, Icy Assassin" == some (2, 2)],
  p "Wolverine, Fierce Fighter" { hand := ["Wolverine, Fierce Fighter", "Lightning Strike"], theirs := ["Serra Angel"] } [.cast "Wolverine, Fierce Fighter", .pick ["Serra Angel"], .resolve, .cast "Lightning Strike", .pick ["Wolverine, Fierce Fighter"]]
    fun r => [onField r "Wolverine, Fierce Fighter" == 1, damageOn r "Wolverine, Fierce Fighter" == [3], damageOn r "Serra Angel" == [3], r.has "Wolverine, Fierce Fighter" .haste],
  p "Worlds Within Worlds" { field := ["Bear Cub"], hand := ["Worlds Within Worlds", "Serra Angel", "Opt"], theirs := ["Savannah Lions"], theirHand := ["Fire Elemental", "Aegis Turtle"] }
    [.cast "Worlds Within Worlds", .pick ["Serra Angel"]] (fun r => [fieldOf r "Serra Angel" 0 == 1, fieldOf r "Fire Elemental" 1 == 1, inHand r "Aegis Turtle" 1 == 1, inHand r "Bear Cub" == 1, inHand r "Savannah Lions" 1 == 1, exiled r "Worlds Within Worlds" == 1])
    [.pick ["Fire Elemental"]]]

/-- Awkward cases.  There are no published rulings for this set, so these follow from the rules named. -/
private def rulings : List Test := [
  p "Ruling: Ares dies too" { field := ["Ares, God of War"], theirs := ["Serra Angel"] } [.attack ["Ares, God of War"], .wait .main2] (fun r => [inHand r "Ares, God of War" == 1, yard r "Serra Angel" == 1]) [.block [("Serra Angel", "Ares, God of War")]], -- 603.10a
  p "Ruling: Ares and a borrowed creature" { field := ["Ares, God of War"], hand := ["Evil's Thrall"], theirs := ["Bear Cub", "Serra Angel"] } [.cast "Evil's Thrall", .pick ["Bear Cub"], .resolve, .attack ["Ares, God of War", "Bear Cub"], .wait .main2] -- 400.3
    (fun r => [inHand r "Bear Cub" 1 == 1, r.life 1 == 16]) [.block [("Serra Angel", "Bear Cub")]],
  p "Ruling: counters a creature enters with were put on it" { field := ["Ant-Man, Colony Commander"], hand := ["The Ruinous Wrecking Crew"] } [.cast "The Ruinous Wrecking Crew", .num 1, .pick []] fun r => [onField r "Insect" == 1, r.pt "The Ruinous Wrecking Crew" == some (3, 3)], -- 122.6, 122.6a
  p "Ruling: Cloak and Dagger are gone before the ability resolves" { hand := ["Cloak and Dagger, Entwined", "Unsummon"], theirs := ["Bear Cub"], theirHand := ["Opt"] } -- 610.3b
    [.cast "Cloak and Dagger, Entwined", .pick ["player 1"], .pick ["Bear Cub"], .cast "Unsummon", .pick ["Cloak and Dagger, Entwined"], .yes, .pick ["Opt"]] fun r => [inHand r "Opt" 1 == 1, onField r "Bear Cub" == 1],
  p "Ruling: entering tapped isn't becoming tapped" { field := ["Captain America, Living Legend", "Arnim Zola, Bio-Fanatic"], yard := ["Bear Cub", "Savannah Lions"] } [.use "Arnim Zola, Bio-Fanatic"] fun r => [!r.tapped "Arnim Zola, Bio-Fanatic", r.tapped "Villain"], -- 603.2e
  p "Ruling: The Super Hero Civil War is gone before the chapter resolves" { hand := ["The Super Hero Civil War", "Disenchant"], theirs := ["Serra Angel"] } [.cast "The Super Hero Civil War", .pick ["Serra Angel"], .cast "Disenchant", .pick ["The Super Hero Civil War"]] -- 611.2b
    fun r => [fieldOf r "Serra Angel" 1 == 1],
  p "Ruling: The Kingpin of Crime and a creature that changes later" { field := ["The Kingpin of Crime", "Bear Cub"], hand := ["Super Suit"] } [.attack ["Bear Cub"], .yes, .cast "Super Suit", .pick ["Bear Cub"], .wait .endCombat] fun r => [r.life 0 == 18, r.life 1 == 16], -- 611.2c
  p "Ruling: a copy of a power-up ability isn't activated" { field := ["Scientist Supreme of A.I.M.", "Aerial Doombot"] } [.use "Aerial Doombot", .use "Scientist Supreme of A.I.M.", .pick ["Aerial Doombot"]] fun r => [r.pt "Aerial Doombot" == some (7, 7), r.life 0 == 18], -- 707.10
  p "Ruling: Storm and a spell with two creatures" { field := ["Storm, Windrider", "Bear Cub"], hand := ["HULK SMASH!"], theirs := ["Aegis Turtle"] } [.cast "HULK SMASH!", .no, .pick ["mode 1"], .pick ["Bear Cub"], .pick ["Aegis Turtle"]]
    fun r => [r.has "Bear Cub" .flying, r.has "Aegis Turtle" .flying, damageOn r "Aegis Turtle" == [2]],
  p "Ruling: Taskmaster keeps its own name" { field := ["Taskmaster, Mercenary Mimic", "Kid Loki"] } (nextMain ++ [.pick ["Kid Loki"], .resolve]) fun r => [onField r "Kid Loki" == 1, r.pt "Taskmaster, Mercenary Mimic" == some (1, 1)], -- 704.5j
  p "Ruling: Taskmaster has no other face" { field := ["Taskmaster, Mercenary Mimic"], theirs := ["Bruce Banner"] } (nextMain ++ [.pick ["Bruce Banner"], .resolve, .use "Taskmaster, Mercenary Mimic" 1]) -- 701.27d
    fun r => [r.pt "Taskmaster, Mercenary Mimic" == some (1, 1), tappedLands r == 6],
  p "Ruling: the mana value of a back face, odd" { field := ["Thanos, the Mad Titan", "Cryptic Caves"], theirs := ["King T'Challa"] } [.use "Thanos, the Mad Titan", .pick ["odd"]] (fun r => [onField r "Black Panther, Hope Enduring" == 1]) (fix := turned "King T'Challa"), -- 202.3b
  p "Ruling: the mana value of a back face, even" { field := ["Thanos, the Mad Titan", "Cryptic Caves"], theirs := ["King T'Challa"] } [.use "Thanos, the Mad Titan", .pick ["even"]] (fun r => [yard r "King T'Challa" == 1]) (fix := turned "King T'Challa"), -- 202.3b
  p "Ruling: Wolverine and two blockers" { hand := ["Wolverine, Fierce Fighter"], theirs := ["Savannah Lions", "Bear Cub", "Bear Cub"] } [.cast "Wolverine, Fierce Fighter", .pick ["Savannah Lions"], .resolve, .attack ["Wolverine, Fierce Fighter"], .wait .main2] -- 510.2
    (fun r => [damageOn r "Wolverine, Fierce Fighter" == [4]]) [.block [("Bear Cub", "Wolverine, Fierce Fighter"), ("Bear Cub", "Wolverine, Fierce Fighter")]],
  p "Ruling: Spider-Woman is gone before the ability resolves" { hand := ["Spider-Woman, Secret Agent", "Unsummon"], theirs := ["Serra Angel"] } -- 611.2b
    ([.cast "Spider-Woman, Secret Agent", .pick ["Serra Angel"], .cast "Unsummon", .pick ["Spider-Woman, Secret Agent"], .resolve] ++ theirMain) fun r => [!r.tapped "Serra Angel", r.game.turn == 6],
  p "Ruling: Vision Quest looks in both places" { hand := ["Vision Quest"], yard := ["Aerial Doombot"], library := ["Opt"] } [.cast "Vision Quest", .num 1, .pick ["library, or both"], .yes] fun r => [r.pt "Aerial Doombot" == some (2, 2), yard r "Aerial Doombot" == 0], -- 701.23
  -- 301.5c
  p "Ruling: a creature that is an Equipment isn't attached" { field := ["Absorbing Man", "Goldvein Pick", "Bear Cub"] } (nextMain ++ [.pick ["Goldvein Pick"], .resolve, .use "Absorbing Man", .pick ["Bear Cub"]]) fun r => [r.pt "Bear Cub" == some (2, 2)]]

def gold : List Test := gold1 ++ gold2 ++ gold3 ++ rulings

end MTG.Test.MSH
