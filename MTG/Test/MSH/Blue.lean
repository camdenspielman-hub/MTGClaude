import MTG.Test.MSH.Common

/-! # Scenarios for Marvel Super Heroes: blue cards -/

namespace MTG.Test.MSH
open MTG.Cards

private def blue1 : List Test := [
  p "Aerial Doombot" { hand := ["Aerial Doombot"] } [.cast "Aerial Doombot", .resolve, .use "Aerial Doombot"]
    fun r => [r.pt "Aerial Doombot" == some (4, 4), tappedLands r == 6, r.has "Aerial Doombot" .flying],
  p "A.I.M. Scientists, a nonland card" { hand := ["A.I.M. Scientists", "Forest"], library := ["Opt"] } [.cast "A.I.M. Scientists", .pick ["Opt"]]
    fun r => [r.pt "A.I.M. Scientists" == some (4, 4), yard r "Opt" == 1],
  p "A.I.M. Scientists, a land" { hand := ["A.I.M. Scientists", "Forest"], library := ["Opt"] } [.cast "A.I.M. Scientists", .pick ["Forest"]]
    fun r => [r.pt "A.I.M. Scientists" == some (3, 3), inHand r "Opt" == 1],
  p "A.I.M. Scientists, landcycling" { hand := ["A.I.M. Scientists"], library := ["Cryptic Caves", "Forest"] } [.use "A.I.M. Scientists", .pick ["Forest"]]
    fun r => [inHand r "Forest" == 1, yard r "A.I.M. Scientists" == 1],
  p "Atlantean Cavalry" { field := ["Atlantean Cavalry"], hand := ["Quick Study", "Opt"] } [.cast "Quick Study", .resolve, .cast "Opt"]
    fun r => [r.pt "Atlantean Cavalry" == some (4, 3), r.has "Atlantean Cavalry" .vigilance],
  p "Atlantean Cavalry, one card" { field := ["Atlantean Cavalry"], hand := ["Opt"] } [.cast "Opt"] fun r => [r.pt "Atlantean Cavalry" == some (3, 2)],
  p "Atlantis Attacks, a Leviathan" { hand := ["Atlantis Attacks"], theirs := ["Bear Cub"] } [.cast "Atlantis Attacks", .pick ["mode 0"], .pick ["player 1"]]
    fun r => [fieldOf r "Leviathan" 1 == 1, r.pt "Leviathan" == some (6, 5), r.has "Leviathan" .hexproof, onField r "Bear Cub" == 1],
  p "Atlantis Attacks, back to hand" { hand := ["Atlantis Attacks"], theirs := ["Bear Cub", "Phyrexian Arena", "Serra Angel"] }
    [.cast "Atlantis Attacks", .pick ["mode 1"], .pick ["Phyrexian Arena", "Serra Angel"]]
    fun r => [inHand r "Phyrexian Arena" 1 == 1, inHand r "Serra Angel" 1 == 1, onField r "Bear Cub" == 1],
  p "Atlantis Attacks with teamwork" { field := ["Fire Elemental"], hand := ["Atlantis Attacks"], theirs := ["Bear Cub"] }
    [.cast "Atlantis Attacks", .yes, .pick ["mode 0", "mode 1"], .pick ["player 0"], .pick ["Bear Cub"], .pick ["Fire Elemental"]]
    fun r => [fieldOf r "Leviathan" 0 == 1, inHand r "Bear Cub" 1 == 1, r.tapped "Fire Elemental"],
  p "Attuma, Atlantean Warlord" { field := ["Attuma, Atlantean Warlord", "Atlantean Cavalry", "Bear Cub"] }
    [.attack ["Attuma, Atlantean Warlord", "Atlantean Cavalry"], .wait .endCombat]
    fun r => [r.handSize 0 == 1, r.pt "Atlantean Cavalry" == some (4, 3), r.pt "Attuma, Atlantean Warlord" == some (3, 4), r.life 1 == 13],
  p "Attuma and an attack without Merfolk" { field := ["Attuma, Atlantean Warlord", "Bear Cub"] } [.attack ["Bear Cub"], .wait .endCombat]
    fun r => [r.handSize 0 == 0, r.life 1 == 18],
  p "Bold Biochemist" { field := ["Bold Biochemist"] } [.use "Bold Biochemist"] fun r => [r.pt "Bold Biochemist" == some (2, 4), r.handSize 0 == 2],
  p "Bruce Banner" { field := ["Bruce Banner"] } [.use "Bruce Banner" 0, .num 2] fun r => [r.handSize 0 == 2, tappedLands r == 4, r.tapped "Bruce Banner"],
  p "Bruce Banner transforms" { field := ["Bruce Banner"] } [.use "Bruce Banner" 1]
    fun r => [r.pt "The Incredible Hulk" == some (8, 8), r.has "The Incredible Hulk" .reach, r.has "The Incredible Hulk" .trample],
  p "The Incredible Hulk cast, and hurt" { hand := ["Bruce Banner", "Burst Lightning"] }
    [.cast "Bruce Banner" 1, .resolve, .cast "Burst Lightning", .no, .pick ["The Incredible Hulk"]]
    fun r => [r.pt "The Incredible Hulk" == some (9, 9), tappedLands r == 7],
  p "The Incredible Hulk attacks again" { field := ["Bruce Banner"], theirs := ["Bear Cub"] }
    [.attack ["The Incredible Hulk"], .num 6, .wait .endCombat, .attack ["The Incredible Hulk"], .wait .main2]
    (fun r => [r.life 1 == 5, r.pt "The Incredible Hulk" == some (9, 9), yard r "Bear Cub" == 1]) [.block [("Bear Cub", "The Incredible Hulk")]] (turned "Bruce Banner"),
  p "Depower on an attacker" { hand := ["Depower"], theirs := ["Serra Angel"] }
    [.wait .endStep, .wait .declareAttackers, .cast "Depower", .pick ["Serra Angel"], .wait .endCombat]
    (fun r => [r.life 0 == 20, tappedLands r == 1, r.handSize 0 == 1]) [main, .attack ["Serra Angel"]],
  p "Depower on another creature" { hand := ["Depower"], theirs := ["Serra Angel"] } [.cast "Depower", .pick ["Serra Angel"]]
    fun r => [r.pt "Serra Angel" == some (0, 4), tappedLands r == 3, r.handSize 0 == 1],
  p "Echo, Perceptive Prodigy" { field := ["Echo, Perceptive Prodigy", "Patriot, Shield Wielder", "Bear Cub", "Savannah Lions"] }
    [.use "Patriot, Shield Wielder", .pick ["Bear Cub"], .use "Echo, Perceptive Prodigy", .pick ["Patriot, Shield Wielder"], .pick ["Savannah Lions"]]
    fun r => [r.pt "Bear Cub" == some (4, 2), r.pt "Savannah Lions" == some (4, 1), r.has "Savannah Lions" .hexproof, r.tapped "Echo, Perceptive Prodigy", tappedLands r == 3],
  p "Echo copies a triggered ability" { field := ["Echo, Perceptive Prodigy"], hand := ["Helpful Hunter"] }
    [.cast "Helpful Hunter", .once "Helpful Hunter", .use "Echo, Perceptive Prodigy", .pick ["Helpful Hunter"]] fun r => [r.handSize 0 == 2],
  never <| p "Echo and an ability of another source" { field := ["Echo, Perceptive Prodigy", "Futurist Forge"] } [.use "Futurist Forge", .use "Echo, Perceptive Prodigy"]
    fun r => [r.handSize 0 == 3, !r.tapped "Echo, Perceptive Prodigy"],
  p "Falcon, Winged Wonder" { hand := ["Falcon, Winged Wonder"], library := ["Forest", "Opt"] } ([.cast "Falcon, Winged Wonder"] ++ nextMain ++ [.attack ["Redwing"], .pick ["Opt"], .wait .endCombat])
    fun r => [r.pt "Redwing" == some (1, 1), r.has "Redwing" .flying, hasType r "Redwing" .scout, r.life 1 == 19, yard r "Opt" == 1],
  p "Falcon's Wing Harness" { field := ["Bear Cub"], hand := ["Falcon's Wing Harness"], theirHand := ["Stab"] } [.cast "Falcon's Wing Harness", .pick ["Bear Cub"], .resolve, .wait .main2]
    (fun r => [r.pt "Bear Cub" == some (3, 3), r.has "Bear Cub" .flying, yard r "Stab" == 1]) [.wait .beginCombat, .cast "Stab", .pick ["Bear Cub"], .no]]

private def blue2 : List Test := [
  p "Frozen in Ice" { hand := ["Frozen in Ice"], theirs := ["Serra Angel"] } [.cast "Frozen in Ice", .pick ["Serra Angel"], .wait .endStep, .wait .upkeep, .wait .main1]
    fun r => [r.tapped "Serra Angel", !r.has "Serra Angel" .flying, r.game.active == 1],
  p "Futurist Forge" { hand := ["Futurist Forge"] } [.cast "Futurist Forge", .resolve, .use "Futurist Forge"] fun r => [r.handSize 0 == 3, yard r "Futurist Forge" == 1],
  p "Giant-Sized Flying Ant taps" { hand := ["Giant-Sized Flying Ant"], theirs := ["Serra Angel"] } [.cast "Giant-Sized Flying Ant", .pick ["mode 0"], .pick ["Serra Angel"]]
    fun r => [r.tapped "Serra Angel", r.has "Giant-Sized Flying Ant" .flying],
  p "Giant-Sized Flying Ant untaps" { field := ["Bear Cub"], hand := ["Giant-Sized Flying Ant"] } ([.attack ["Bear Cub"]] ++ theirMain ++ [.cast "Giant-Sized Flying Ant", .pick ["mode 1"], .pick ["Bear Cub"]])
    fun r => [!r.tapped "Bear Cub", r.life 1 == 18, r.game.turn == 6],
  p "Hydraulic Helper, an artifact" { field := ["Hydraulic Helper"], hand := ["Aerial Doombot"], noLands := true } [.cast "Aerial Doombot"]
    fun r => [onField r "Aerial Doombot" == 1, r.tapped "Hydraulic Helper", r.has "Hydraulic Helper" .defender],
  p "Hydraulic Helper, another spell" { field := ["Hydraulic Helper"], hand := ["Opt"], noLands := true } [.cast "Opt"] fun r => [inHand r "Opt" == 1, !r.tapped "Hydraulic Helper"],
  p "Hydraulic Helper, an ability" { field := ["Hydraulic Helper", "Futurist Forge", "Forest", "Forest", "Forest"], noLands := true } [.use "Futurist Forge"] fun r => [r.handSize 0 == 2],
  p "I Am Iron Man" { field := ["Goldvein Pick"], hand := ["I Am Iron Man"] } [.cast "I Am Iron Man", .pick ["Goldvein Pick"]]
    fun r => [r.pt "Goldvein Pick" == some (4, 4), isType r "Goldvein Pick" .creature, r.has "Goldvein Pick" .flying, r.handSize 0 == 1],
  p "I Am Iron Man on a creature" { field := ["Bear Cub"], hand := ["I Am Iron Man"] } [.cast "I Am Iron Man", .pick ["Bear Cub"]]
    fun r => [r.pt "Bear Cub" == some (4, 4), isType r "Bear Cub" .artifact],
  p "Iron Lad, Diverging Destiny" { field := ["Iron Lad, Diverging Destiny"], library := ["Goldvein Pick", "Opt"] } [.use "Iron Lad, Diverging Destiny"]
    fun r => [inHand r "Goldvein Pick" == 1, r.handSize 0 == 1],
  p "Iron Lad and another card" { field := ["Iron Lad, Diverging Destiny"], library := ["Opt"] } [.use "Iron Lad, Diverging Destiny"] fun r => [r.handSize 0 == 0, onTop r 1 == ["Opt"]],
  p "Ironheart, Clever Champion" { field := ["Goldvein Pick", "Futurist Forge", "Island", "Island", "Island"], hand := ["Ironheart, Clever Champion"], noLands := true }
    [.cast "Ironheart, Clever Champion", .pick ["Goldvein Pick", "Futurist Forge"]] fun r => [onField r "Ironheart, Clever Champion" == 1, r.tapped "Futurist Forge"],
  p "Ironheart helps with other spells" { field := ["Ironheart, Clever Champion", "Goldvein Pick", "Island", "Island"], hand := ["Quick Study"], noLands := true }
    [.cast "Quick Study", .pick ["Goldvein Pick"]] fun r => [r.handSize 0 == 2, r.tapped "Goldvein Pick"],
  p "Ironheart doesn't help with creatures" { field := ["Ironheart, Clever Champion", "Goldvein Pick", "Forest"], hand := ["Bear Cub"], noLands := true }
    [.cast "Bear Cub"] fun r => [inHand r "Bear Cub" == 1],
  p "Justice, Vance Astrovik, a permanent of the other player" { hand := ["Justice, Vance Astrovik"], theirs := ["Phyrexian Arena"] } [.cast "Justice, Vance Astrovik", .pick ["Phyrexian Arena"]]
    fun r => [inHand r "Phyrexian Arena" 1 == 1, r.pt "Justice, Vance Astrovik" == some (2, 2)],
  p "Justice, Vance Astrovik, a permanent of its own side" { field := ["Goldvein Pick"], hand := ["Justice, Vance Astrovik", "Unsummon", "Hero's Downfall"] }
    [.cast "Justice, Vance Astrovik", .pick ["Goldvein Pick"], .resolve, .cast "Hero's Downfall"]
    fun r => [inHand r "Goldvein Pick" == 1, yard r "Justice, Vance Astrovik" == 1],
  p "Justice grows" { field := ["Justice, Vance Astrovik", "Bear Cub", "Savannah Lions"], hand := ["Unsummon", "Hero's Downfall"] }
    [.cast "Unsummon", .pick ["Bear Cub"], .resolve, .cast "Hero's Downfall", .pick ["Savannah Lions"]] fun r => [r.pt "Justice, Vance Astrovik" == some (3, 3)],
  p "Kang the Conqueror" { field := ["Kang the Conqueror", "Bold Biochemist"] }
    [.use "Kang the Conqueror", .wait .endStep, .wait .upkeep, .use "Bold Biochemist"]
    -- the extra turn is turn 6, so the next chance is turn 7
    fun r => [r.pt "Kang the Conqueror" == some (5, 6), r.pt "Bold Biochemist" == some (2, 4), r.game.turn == 7, r.game.active == 1],
  p "Kid Loki" { field := ["Kid Loki", "Bear Cub", "Savannah Lions"], hand := ["Take Up the Shield"] } [.cast "Take Up the Shield", .pick ["Bear Cub"]]
    (fun r => [r.has "Bear Cub" .hexproof, !r.has "Savannah Lions" .hexproof, !r.has "Kid Loki" .hexproof]) (fix := withCounters "Savannah Lions" .p1p1 1),
  p "Kid Loki, a second card" { field := ["Kid Loki"], hand := ["Quick Study"] } [.cast "Quick Study"] fun r => [r.pt "Kid Loki" == some (2, 2), r.has "Kid Loki" .hexproof],
  p "Kid Loki on the next turn" { field := ["Kid Loki"], hand := ["Quick Study"] } [.cast "Quick Study", .wait .endStep, .wait .upkeep] fun r => [!r.has "Kid Loki" .hexproof],
  p "Leader, Super-Genius" { field := ["Leader, Super-Genius", "Bear Cub"], library := ["Opt", "Forest", "Swamp"] } [.pick ["Bear Cub"], .pick ["Opt"], .wait .main2]
    fun r => [r.pt "Bear Cub" == some (3, 3), inHand r "Forest" == 1, r.handSize 0 == 1, yard r "Opt" == 1],
  p "Loki, God of Mischief" { field := ["Loki, God of Mischief", "Patriot, Shield Wielder", "Raft Security Officer"], theirs := ["Bear Cub"] }
    [.use "Patriot, Shield Wielder", .pick ["Loki, God of Mischief"], .resolve, .use "Raft Security Officer", .pick ["Bear Cub"]] fun r => [r.handSize 0 == 1, r.tapped "Bear Cub"],
  p "Loki and a player as target" { field := ["Loki, God of Mischief", "HYDRA Assault Robot"], hand := ["Goldvein Pick"] } [.cast "Goldvein Pick", .pick ["player 1"]]
    fun r => [r.handSize 0 == 1, r.life 1 == 19],
  p "Loki and a spell" { field := ["Loki, God of Mischief"], hand := ["Giant Growth"] } [.cast "Giant Growth", .pick ["Loki, God of Mischief"]] fun r => [r.handSize 0 == 0],
  p "Loki and a card in a graveyard" { field := ["Loki, God of Mischief"], hand := ["Unliving Legionnaire"], yard := ["Bear Cub"] }
    [.cast "Unliving Legionnaire", .resolve, .use "Unliving Legionnaire", .pick ["Bear Cub"]] fun r => [r.handSize 0 == 1, inHand r "Bear Cub" == 1],
  p "Mister Fantastic, Reed Richards" { field := ["Mister Fantastic, Reed Richards"], hand := ["Release the Dogs"] } [.cast "Release the Dogs", .yes]
    fun r => [r.handSize 0 == 1, onField r "Dog" == 4, r.has "Mister Fantastic, Reed Richards" .reach],
  p "Mister Fantastic and a card" { field := ["Mister Fantastic, Reed Richards"], hand := ["Bear Cub"] } [.cast "Bear Cub"] fun r => [r.handSize 0 == 0],
  p "Ms. Marvel, Kamala Khan" { field := ["Ms. Marvel, Kamala Khan"], hand := ["Giant Growth", "Opt", "Forest", "Forest"] } [.cast "Giant Growth", .pick ["Ms. Marvel, Kamala Khan"], .resolve, .cast "Opt"]
    -- four cards in hand, then three and one more
    fun r => [r.handSize 0 == 4, r.pt "Ms. Marvel, Kamala Khan" == some (7, 7), r.has "Ms. Marvel, Kamala Khan" .reach],
  p "Ms. Marvel and a large hand" { field := ["Ms. Marvel, Kamala Khan"], hand := List.replicate 9 "Forest" } [.wait .endStep, .wait .upkeep] fun r => [r.handSize 0 == 9]]

private def blue3 : List Test := [
  p "Falcon's Wing Harness and Super Suit, equip" { field := ["Falcon's Wing Harness", "Super Suit", "Bear Cub"] } [.use "Falcon's Wing Harness", .pick ["Bear Cub"], .resolve, .use "Super Suit", .pick ["Bear Cub"]]
    fun r => [r.pt "Bear Cub" == some (4, 5), r.has "Bear Cub" .ward, tappedLands r == 5],
  p "Multiversal Incursion" { field := ["Kid Loki", "Bear Cub"], hand := ["S.H.I.E.L.D. Deployment Drone", "Multiversal Incursion"] }
    [.cast "S.H.I.E.L.D. Deployment Drone", .resolve, .cast "Multiversal Incursion"]
    -- the first Soldier isn't copied; the copy of the Drone makes another one
    fun r => [onField r "Kid Loki" == 2, onField r "Bear Cub" == 2, onField r "S.H.I.E.L.D. Deployment Drone" == 2, onField r "Soldier" == 2],
  p "Namor the Sub-Mariner" { field := ["Namor the Sub-Mariner"], hand := ["Omniscience"] } [.cast "Omniscience"]
    fun r => [onField r "Merfolk" == 3, r.pt "Namor the Sub-Mariner" == some (4, 4), r.pt "Merfolk" == some (1, 1)],
  p "Namor without blue symbols" { field := ["Namor the Sub-Mariner"], hand := ["Stab", "Aerial Doombot"], theirs := ["Bear Cub"] } [.cast "Stab", .pick ["Bear Cub"], .resolve, .cast "Aerial Doombot"]
    fun r => [onField r "Merfolk" == 0, r.pt "Namor the Sub-Mariner" == some (1, 4)],
  p "Pym Particles" { field := ["Bear Cub"], hand := ["Pym Particles"], theirs := ["Serra Angel"] } [.cast "Pym Particles", .pick ["Bear Cub"], .resolve, .attack ["Bear Cub"], .wait .endCombat]
    fun r => [r.life 1 == 18, !r.tapped "Bear Cub", !canBlock r "Serra Angel" "Bear Cub", r.handSize 0 == 1],
  p "Rewrite History" { field := ["Rewrite History", "Bear Cub", "Savannah Lions"], hand := ["Forest"], yard := ["Opt", "Stab", "Swab Goblin"] }
    [.attack ["Bear Cub", "Savannah Lions"], .pick ["Forest"], .pick ["Opt", "Stab"], .wait .endCombat]
    (fun r => [yard r "Rewrite History" == 1, yard r "Forest" == 1, inHand r "Opt" == 1, inHand r "Stab" == 1, r.handSize 0 == 3]) (fix := withCounters "Rewrite History" (.named "plan") 3),
  p "Rewrite History, one counter for two creatures" { field := ["Rewrite History", "Bear Cub", "Savannah Lions"] } [.attack ["Bear Cub", "Savannah Lions"], .wait .endCombat]
    fun r => [r.counters "Rewrite History" (.named "plan") == 1, r.game.players[0]!.graveyard.length == 1],
  p "Secret Invasion" { field := ["Bear Cub"], hand := ["Secret Invasion"], theirs := ["Serra Angel"] } [.cast "Secret Invasion", .pick ["Bear Cub"], .pick ["Serra Angel"]]
    fun r => [fieldOf r "Serra Angel" 0 == 1, r.pt "Serra Angel" == some (4, 4), onField r "Bear Cub" == 0, exiled r "Serra Angel" == 1, r.has "Serra Angel" .ward],
  p "Secret Invasion ends" { field := ["Bear Cub"], hand := ["Secret Invasion", "Disenchant"], theirs := ["Serra Angel"] }
    [.cast "Secret Invasion", .pick ["Bear Cub"], .pick ["Serra Angel"], .resolve, .cast "Disenchant", .pick ["Secret Invasion"]]
    fun r => [fieldOf r "Serra Angel" 1 == 1, fieldOf r "Bear Cub" 0 == 1],
  p "S.H.I.E.L.D. Deployment Drone" { hand := ["S.H.I.E.L.D. Deployment Drone"] } [.cast "S.H.I.E.L.D. Deployment Drone"]
    fun r => [r.pt "Soldier" == some (1, 1), r.has "S.H.I.E.L.D. Deployment Drone" .flying],
  p "S.H.I.E.L.D. Flying Car" { field := ["Helpful Hunter"], hand := ["S.H.I.E.L.D. Flying Car"] } [.cast "S.H.I.E.L.D. Flying Car", .pick ["Helpful Hunter"], .resolve]
    fun r => [exiled r "Helpful Hunter" == 1, !isType r "S.H.I.E.L.D. Flying Car" .creature],
  p "S.H.I.E.L.D. Flying Car, the creature returns" { field := ["Helpful Hunter"], hand := ["S.H.I.E.L.D. Flying Car"] }
    (theirMain ++ [.cast "S.H.I.E.L.D. Flying Car", .pick ["Helpful Hunter"], .wait .endStep, .wait .upkeep]) fun r => [onField r "Helpful Hunter" == 1, r.game.step == .draw, r.handSize 0 == 2],
  p "S.H.I.E.L.D. Flying Car attacks" { field := ["S.H.I.E.L.D. Flying Car", "Bear Cub"] } [.use "S.H.I.E.L.D. Flying Car", .pick ["Bear Cub"], .attack ["S.H.I.E.L.D. Flying Car"], .wait .endCombat]
    fun r => [r.life 1 == 17, r.tapped "Bear Cub", r.has "S.H.I.E.L.D. Flying Car" .flying],
  p "Shuri, Wakandan Inventor" { field := ["Shuri, Wakandan Inventor", "The Mind Stone"], hand := ["Goldvein Pick"] }
    [.cast "Goldvein Pick", .resolve, .use "Shuri, Wakandan Inventor", .pick ["Goldvein Pick"], .pick ["The Mind Stone"]]
    fun r => [onField r "The Mind Stone" == 2, onField r "Goldvein Pick" == 0],
  p "Shuri and an artifact spell" { field := ["Shuri, Wakandan Inventor"], hand := ["Goldvein Pick", "Super Suit"] } [.cast "Goldvein Pick", .resolve, .cast "Super Suit"]
    fun r => [onField r "Super Suit" == 1, tappedLands r == 2],
  p "Shuri's copy ends" { field := ["Shuri, Wakandan Inventor", "The Mind Stone", "Goldvein Pick"] }
    [.use "Shuri, Wakandan Inventor", .pick ["Goldvein Pick"], .pick ["The Mind Stone"], .wait .endStep, .wait .upkeep] fun r => [onField r "The Mind Stone" == 1, onField r "Goldvein Pick" == 1],
  p "Stature, Size Shifter" { hand := ["Stature, Size Shifter"], theirs := ["Bear Cub"] } [.cast "Stature, Size Shifter", .resolve, .use "Stature, Size Shifter", .num 3]
    fun r => [r.pt "Stature, Size Shifter" == some (4, 4), tappedLands r == 5, canBlock r "Bear Cub" "Stature, Size Shifter"],
  p "Stature while it's small" { field := ["Stature, Size Shifter"], theirs := ["Bear Cub"] } [.resolve] fun r => [!canBlock r "Bear Cub" "Stature, Size Shifter"],
  p "Super Intelligence" { field := ["Bear Cub"], hand := ["Super Intelligence"] } ([.cast "Super Intelligence", .pick ["Bear Cub"]] ++ nextMain) fun r => [r.handSize 0 == 2, r.handSize 1 == 1],
  p "Super Intelligence on a creature of the other player" { hand := ["Super Intelligence"], theirs := ["Bear Cub"] } ([.cast "Super Intelligence", .pick ["Bear Cub"]] ++ theirMain) fun r => [r.handSize 0 == 0, r.handSize 1 == 2],
  p "Super Suit" { field := ["Bear Cub"], hand := ["Super Suit"] } [.cast "Super Suit", .pick ["Bear Cub"]] (fun r => [r.pt "Bear Cub" == some (3, 4), !r.tapped "Bear Cub"]) (fix := tappedAtFirst "Bear Cub"),
  p "Thirst for Knowledge, an artifact" { hand := ["Thirst for Knowledge", "Goldvein Pick"] } [.cast "Thirst for Knowledge", .yes] fun r => [r.handSize 0 == 3, yard r "Goldvein Pick" == 1],
  p "Thirst for Knowledge, two cards" { hand := ["Thirst for Knowledge", "Goldvein Pick", "Opt", "Forest"] } [.cast "Thirst for Knowledge", .no, .pick ["Opt", "Forest"]]
    fun r => [r.handSize 0 == 4, inHand r "Goldvein Pick" == 1],
  p "Tony Stark" { field := ["Tony Stark"], library := ["Bear Cub", "Opt", "Goldvein Pick", "Forest", "Island"] } [.use "Tony Stark" 0, .pick ["Goldvein Pick"]]
    fun r => [inHand r "Goldvein Pick" == 1, onTop r 1 == ["Island"]],
  p "Tony Stark transforms" { field := ["Tony Stark"], hand := ["Goldvein Pick", "Futurist Forge"] } [.use "Tony Stark" 1, .resolve, .pick ["Goldvein Pick"], .wait .declareAttackers]
    fun r => [r.pt "The Invincible Iron Man" == some (6, 6), tappedLands r == 6, r.handSize 0 == 1],
  p "The Invincible Iron Man cast" { hand := ["Tony Stark", "Futurist Forge"] } [.cast "Tony Stark" 1, .resolve, .pick ["Futurist Forge"], .attack ["The Invincible Iron Man"], .wait .endCombat]
    fun r => [r.life 1 == 15, onField r "Futurist Forge" == 1, r.handSize 0 == 1, isType r "The Invincible Iron Man" .artifact],
  p "Trickster's Stratagem, second from the top" { field := ["Bear Cub"], hand := ["Trickster's Stratagem", "Stab"], theirs := ["Serra Angel"], theirLibrary := ["Opt"] }
    [.cast "Trickster's Stratagem", .pick ["Serra Angel"], .pick ["Bear Cub"], .pick ["Stab"]] (fun r => [onTop r 2 1 == ["Opt", "Serra Angel"], r.pt "Bear Cub" == some (3, 3)]) [.pick ["second from the top"]],
  p "Trickster's Stratagem, the bottom" { hand := ["Trickster's Stratagem"], theirs := ["Serra Angel"] } [.cast "Trickster's Stratagem", .pick ["Serra Angel"]]
    (fun r => [onTop r 20 1 == List.replicate 20 "Wastes", inLibrary r "Serra Angel" == 1]) [.pick ["bottom"]],
  p "We Say Thee Nay!" { hand := ["We Say Thee Nay!"], theirHand := ["Serra Angel"] } [.cast "We Say Thee Nay!", .pick ["Serra Angel"]]
    (fun r => [yard r "Serra Angel" == 1]) [main, .cast "Serra Angel", .no],
  p "We Say Thee Nay!, paid" { hand := ["We Say Thee Nay!"], theirHand := ["Serra Angel"] } [.cast "We Say Thee Nay!", .pick ["Serra Angel"]]
    (fun r => [onField r "Serra Angel" == 1, tappedLands r 1 == 7]) [main, .cast "Serra Angel", .yes],
  p "We Say Thee Nay! with teamwork" { field := ["Bear Cub"], hand := ["We Say Thee Nay!"], theirHand := ["Serra Angel"] } [.cast "We Say Thee Nay!", .yes, .pick ["Serra Angel"], .pick ["Bear Cub"]]
    (fun r => [onField r "Serra Angel" == 1, tappedLands r 1 == 9]) [main, .cast "Serra Angel", .yes],
  p "Wiccan, Rising Magician" { field := ["Wiccan, Rising Magician", "Helpful Hunter"], hand := ["Opt"] } [.cast "Opt", .pick ["Helpful Hunter"], .wait .endStep, .wait .upkeep]
    fun r => [r.handSize 0 == 2, onField r "Helpful Hunter" == 1],
  p "The Wondrous Wasp" { hand := ["The Wondrous Wasp"], theirs := ["Serra Angel"] } [.cast "The Wondrous Wasp", .pick ["Serra Angel"]]
    fun r => [r.tapped "Serra Angel", !r.has "Serra Angel" .flying, r.has "The Wondrous Wasp" .flying],
  p "The Wondrous Wasp leaves" { hand := ["The Wondrous Wasp", "Stab"], theirs := ["Serra Angel"] } [.cast "The Wondrous Wasp", .pick ["Serra Angel"], .resolve, .cast "Stab", .pick ["The Wondrous Wasp"]]
    fun r => [r.has "Serra Angel" .flying]]

/-- Awkward cases.  There are no published rulings for this set, so these follow from the rules named. -/
private def rulings : List Test := [
  p "Ruling: a copied ability turns a permanent only once" { field := ["Bruce Banner", "Echo, Perceptive Prodigy"] } [.use "Bruce Banner" 1, .use "Echo, Perceptive Prodigy", .pick ["Bruce Banner"]] -- 701.27g
    fun r => [onField r "The Incredible Hulk" == 1, onField r "Bruce Banner" == 0, tappedLands r == 7],
  p "Ruling: a copied ability has the same X" { field := ["Bruce Banner", "Echo, Perceptive Prodigy"] } [.use "Bruce Banner" 0, .num 2, .use "Echo, Perceptive Prodigy", .pick ["Bruce Banner"]] fun r => [r.handSize 0 == 4], -- 707.10
  p "Ruling: Secret Invasion and counters" { field := ["Bear Cub"], hand := ["Secret Invasion"], theirs := ["Serra Angel"] } [.cast "Secret Invasion", .pick ["Bear Cub"], .pick ["Serra Angel"]] -- 707.2
    (fun r => [r.pt "Serra Angel" == some (5, 5)]) (fix := withCounters "Bear Cub" .p1p1 1),
  p "Ruling: The Wondrous Wasp is gone before its ability resolves" { hand := ["The Wondrous Wasp", "Unsummon"], theirs := ["Serra Angel"] } -- 611.2b
    [.cast "The Wondrous Wasp", .pick ["Serra Angel"], .cast "Unsummon", .pick ["The Wondrous Wasp"]] fun r => [r.tapped "Serra Angel", r.has "Serra Angel" .flying],
  p "Ruling: a keyword counter put on after the abilities were lost" { field := ["Bear Cub", "Claim the Kingdom"], hand := ["Frozen in Ice", "Forest"] } -- 122.1b, 613.7
    [.cast "Frozen in Ice", .pick ["Bear Cub"], .resolve, .play "Forest", .pick ["Bear Cub"], .pick ["Bear Cub"]] (fun r => [r.has "Bear Cub" .indestructible, r.pt "Bear Cub" == some (3, 3)]) (fix := withCounters "Claim the Kingdom" (.named "plan") 3),
  p "Ruling: a keyword counter put on before the abilities were lost" { field := ["Quicksilver, Brash Blur"], hand := ["Frozen in Ice"] } -- 122.1b, 613.7
    [.use "Quicksilver, Brash Blur", .resolve, .cast "Frozen in Ice", .pick ["Quicksilver, Brash Blur"]] fun r => [!r.has "Quicksilver, Brash Blur" .doubleStrike, !r.has "Quicksilver, Brash Blur" .haste, r.pt "Quicksilver, Brash Blur" == some (2, 2)],
  p "Ruling: Stature was blocked while it could be" { field := ["Stature, Size Shifter"], hand := ["Depower"], theirs := ["Aegis Turtle"] } -- 509.1h
    [.use "Stature, Size Shifter", .num 3, .resolve, .attack ["Stature, Size Shifter"], .wait .declareBlockers, .cast "Depower", .pick ["Stature, Size Shifter"], .wait .endCombat]
    (fun r => [r.life 1 == 20, r.pt "Stature, Size Shifter" == some (0, 4), tappedLands r == 6]) [.block [("Aegis Turtle", "Stature, Size Shifter")]],
  p "Ruling: a token does get to its owner's hand" { field := ["Justice, Vance Astrovik"], hand := ["Hire a Crew", "Unsummon"] } [.cast "Hire a Crew", .resolve, .cast "Unsummon", .pick ["Villain"]] -- 111.7
    fun r => [r.counters "Justice, Vance Astrovik" .p1p1 == 1, onField r "Villain" == 0, r.handSize 0 == 0],
  p "Ruling: an Equipment that was something else for a while" { field := ["Shuri, Wakandan Inventor", "The Mind Stone", "Goldvein Pick", "Bear Cub"] } -- 301.5c, 704.5n
    [.use "Goldvein Pick", .pick ["Bear Cub"], .resolve, .use "Shuri, Wakandan Inventor", .pick ["Goldvein Pick"], .pick ["The Mind Stone"], .wait .endStep, .wait .upkeep] fun r => [r.pt "Bear Cub" == some (2, 2), onField r "Goldvein Pick" == 1],
  p "Ruling: Leader and a creature that connives as it enters" { field := ["Leader, Super-Genius"], hand := ["A.I.M. Scientists"], library := ["Opt", "Forest", "Island"] } [.cast "A.I.M. Scientists", .pick ["Opt"]] -- 614.5
    fun r => [r.pt "A.I.M. Scientists" == some (4, 4), inHand r "Forest" == 1, onTop r 1 == ["Island"]],
  p "Ruling: an exiled token doesn't come back" { hand := ["Hire a Crew", "S.H.I.E.L.D. Flying Car"] } [.cast "Hire a Crew", .resolve, .cast "S.H.I.E.L.D. Flying Car", .pick ["Villain"], .wait .endStep, .wait .upkeep] fun r => [onField r "Villain" == 0], -- 111.8
  p "Ruling: a token copy of a card with its back face up" { field := ["Bruce Banner"], hand := ["Multiversal Incursion"] } [.cast "Multiversal Incursion"] -- 707.8a
    (fun r => [pts r "The Incredible Hulk" == [(8, 8), (8, 8)]]) (fix := turned "Bruce Banner")]

def blue : List Test := blue1 ++ blue2 ++ blue3 ++ rulings

end MTG.Test.MSH
