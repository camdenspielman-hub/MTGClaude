import MTG.Test.MSH.Common

/-! # Scenarios for Marvel Super Heroes: red cards -/

namespace MTG.Test.MSH
open MTG.Cards

private def red1 : List Test := [
  p "Avengers Disassembled, both" { field := ["Serra Angel"], hand := ["Avengers Disassembled"], theirs := ["Bear Cub", "Cryptic Caves"], theirLibrary := ["Opt", "Forest"] }
    [.cast "Avengers Disassembled", .pick ["mode 0", "mode 1"], .pick ["Cryptic Caves"]]
    (fun r => [yard r "Bear Cub" == 1, r.pt "Serra Angel" == some (4, 4), yard r "Cryptic Caves" == 1, landCount r 1 == 16, tappedLands r 1 == 1]) [.yes, .pick ["Forest"]],
  p "Avengers Disassembled, only the land" { hand := ["Avengers Disassembled"], theirs := ["Bear Cub", "Cryptic Caves"], theirLibrary := ["Forest"] }
    [.cast "Avengers Disassembled", .pick ["mode 1"], .pick ["Cryptic Caves"]]
    (fun r => [onField r "Bear Cub" == 1, yard r "Cryptic Caves" == 1, landCount r 1 == 15, inLibrary r "Forest" == 1]) [.no],
  p "Blazing Crescendo" { field := ["Bear Cub"], hand := ["Blazing Crescendo"], library := ["Opt"] } ([.cast "Blazing Crescendo", .pick ["Bear Cub"], .attack ["Bear Cub"]] ++ nextMain ++ [.cast "Opt"])
    fun r => [r.life 1 == 15, yard r "Opt" == 1, r.game.turn == 7],
  p "Crimson Operative" { hand := ["Crimson Operative", "Opt"], library := ["Forest"] } [.cast "Crimson Operative", .resolve, .play "Forest", .cast "Opt"]
    fun r => [r.pt "Crimson Operative" == some (4, 3), landCount r == 16],
  p "Death to Our Enemies" { field := ["Death to Our Enemies"], hand := ["Opt", "Bear Cub"] } [.cast "Opt", .resolve, .cast "Bear Cub"]
    fun r => [onField r "Treasure" == 1, r.tapped "Treasure", r.counters "Death to Our Enemies" (.named "plan") == 1],
  p "Death to Our Enemies, the fourth counter" { field := ["Death to Our Enemies"], hand := ["Opt"], theirs := ["Serra Angel"] }
    [.cast "Opt", .pick ["Serra Angel", "player 1"], .num 4]
    (fun r => [yard r "Serra Angel" == 1, r.life 1 == 17, yard r "Death to Our Enemies" == 1]) (fix := withCounters "Death to Our Enemies" (.named "plan") 3),
  p "Evil's Thrall with a greater Villain" { field := ["Kree Sentinel"], hand := ["Evil's Thrall"], theirs := ["Bear Cub"] } [.cast "Evil's Thrall", .pick ["Bear Cub"], .attack ["Bear Cub"], .wait .endStep, .wait .upkeep]
    (fun r => [r.life 1 == 18, fieldOf r "Bear Cub" 0 == 1, r.game.turn == 6]) (fix := tappedAtFirst "Bear Cub"),
  p "Evil's Thrall, given back after the next turn" { field := ["Kree Sentinel"], hand := ["Evil's Thrall"], theirs := ["Bear Cub"] }
    ([.cast "Evil's Thrall", .pick ["Bear Cub"]] ++ nextMain ++ [.wait .endStep, .wait .upkeep]) fun r => [fieldOf r "Bear Cub" 1 == 1, r.game.turn == 8],
  p "Evil's Thrall with an equal Villain" { field := ["Kree Sentinel"], hand := ["Evil's Thrall"], theirs := ["Serra Angel"] } [.cast "Evil's Thrall", .pick ["Serra Angel"], .attack ["Serra Angel"], .wait .endStep, .wait .upkeep]
    fun r => [r.life 1 == 16, fieldOf r "Serra Angel" 1 == 1],
  p "Fin Fang Foom" { field := ["Fin Fang Foom"], hand := ["Disenchant"], theirs := ["Goldvein Pick", "Phyrexian Arena"] } [.cast "Disenchant", .pick ["Goldvein Pick"], .pick ["Phyrexian Arena"]]
    fun r => [yard r "Goldvein Pick" == 1, yard r "Phyrexian Arena" == 1, r.pt "Fin Fang Foom" == some (5, 7), r.has "Fin Fang Foom" .flying],
  p "Fin Fang Foom and another target" { field := ["Fin Fang Foom", "Bear Cub"], hand := ["Giant Growth", "Super Suit"] } [.cast "Giant Growth", .pick ["Bear Cub"], .resolve, .cast "Super Suit", .pick ["Bear Cub"]]
    fun r => [r.pt "Fin Fang Foom" == some (3, 5)],
  p "Hawkeye, Master Marksman" { field := ["Hawkeye, Master Marksman"], hand := ["Forest"], theirs := ["Bear Cub"] }
    [.attack ["Hawkeye, Master Marksman"], .yes, .yes, .yes, .pick ["mode 0", "mode 1", "mode 2"], .pick ["Bear Cub"], .pick ["player 1"], .wait .endCombat]
    fun r => [r.life 1 == 16, yard r "Forest" == 1, r.handSize 0 == 1, tappedLands r == 3, !canBlock r "Bear Cub" "Hawkeye, Master Marksman"],
  p "Hawkeye, Master Marksman, one payment" { field := ["Hawkeye, Master Marksman"], hand := ["Forest"] }
    [.attack ["Hawkeye, Master Marksman"], .yes, .no, .pick ["mode 1"], .pick ["player 1"], .wait .endCombat]
    fun r => [r.life 1 == 16, inHand r "Forest" == 1, tappedLands r == 1],
  p "Hawkeye, Master Marksman, two payments and one mode" { field := ["Hawkeye, Master Marksman"], hand := ["Forest"] }
    [.attack ["Hawkeye, Master Marksman"], .yes, .yes, .no, .pick ["mode 2"], .wait .endCombat] fun r => [r.life 1 == 18, yard r "Forest" == 1, r.handSize 0 == 1, tappedLands r == 2],
  p "Hawkeye, Master Marksman, nothing paid" { field := ["Hawkeye, Master Marksman"] } [.attack ["Hawkeye, Master Marksman"], .no, .wait .endCombat] fun r => [r.life 1 == 18, tappedLands r == 0],
  p "Hawkeye, Young Avenger" { field := ["Hawkeye, Young Avenger", "Bear Cub"], hand := ["Burst Lightning"] } [.cast "Burst Lightning", .no, .pick ["player 1"], .resolve, .attack ["Bear Cub"], .wait .endCombat]
    fun r => [r.life 1 == 14, r.has "Hawkeye, Young Avenger" .reach],
  p "Hawkeye, Young Avenger, damage to creatures" { field := ["Hawkeye, Young Avenger", "Aegis Turtle"], hand := ["Burst Lightning", "Burst Lightning"], theirs := ["Serra Angel"] }
    [.cast "Burst Lightning", .no, .pick ["Serra Angel"], .resolve, .cast "Burst Lightning", .no, .pick ["Aegis Turtle"]] fun r => [yard r "Serra Angel" == 1, damageOn r "Aegis Turtle" == [2]],
  p "Hawkeye's Bow" { field := ["Hawkeye's Bow", "Bear Cub"] } [.use "Hawkeye's Bow", .pick ["Bear Cub"], .attack ["Bear Cub"], .wait .endCombat] fun r => [r.life 1 == 16, r.has "Bear Cub" .reach, tappedLands r == 1],
  p "Hex Magic" { hand := ["Hex Magic", "Opt", "Forest"], library := ["Bear Cub", "Stab"] } [.cast "Hex Magic", .resolve, .play "Forest", .cast "Opt"]
    fun r => [landCount r == 16, r.handSize 0 == 3, inHand r "Bear Cub" == 1, yard r "Opt" == 1],
  p "Hex Magic on the next turn" { hand := ["Hex Magic", "Opt"], library := ["Bear Cub"] } ([.cast "Hex Magic"] ++ nextMain ++ [.cast "Opt"]) fun r => [yard r "Opt" == 1, r.handSize 0 == 3],
  p "Hire a Crew" { field := ["Bear Cub"], hand := ["Hire a Crew"] } [.cast "Hire a Crew"] fun r => [r.pt "Villain" == some (3, 1), r.pt "Bear Cub" == some (3, 2), r.has "Villain" .menace],
  p "HULK SMASH!, a fight of one side" { field := ["Fire Elemental"], hand := ["HULK SMASH!"], theirs := ["Serra Angel", "Goldvein Pick"] } [.cast "HULK SMASH!", .no, .pick ["mode 1"], .pick ["Fire Elemental"], .pick ["Serra Angel"]]
    fun r => [yard r "Serra Angel" == 1, damageOn r "Fire Elemental" == [0], onField r "Goldvein Pick" == 1],
  p "HULK SMASH! with teamwork" { field := ["Fire Elemental"], hand := ["HULK SMASH!"], theirs := ["Serra Angel", "Goldvein Pick"] }
    [.cast "HULK SMASH!", .yes, .pick ["mode 0", "mode 1"], .pick ["Goldvein Pick"], .pick ["Fire Elemental"], .pick ["Serra Angel"], .pick ["Fire Elemental"]]
    fun r => [yard r "Serra Angel" == 1, yard r "Goldvein Pick" == 1, r.tapped "Fire Elemental"],
  p "Human Torch, Johnny Storm" { field := ["Human Torch, Johnny Storm", "Speed, Young Avenger"], hand := ["Quick Study"] } [.cast "Quick Study", .no] fun r => [r.life 1 == 18, r.has "Human Torch, Johnny Storm" .flying],
  p "Human Torch without another Hero" { field := ["Human Torch, Johnny Storm", "Bear Cub"], hand := ["Quick Study"] } [.cast "Quick Study", .resolve, .use "Human Torch, Johnny Storm"]
    fun r => [r.life 1 == 20, r.pt "Human Torch, Johnny Storm" == some (5, 5), tappedLands r == 10],
  p "HYDRA Assault Robot" { field := ["HYDRA Assault Robot"], hand := ["Aerial Doombot", "Agents of HYDRA", "Bear Cub"] } [.cast "Aerial Doombot", .resolve, .cast "Agents of HYDRA", .resolve, .cast "Bear Cub"]
    fun r => [r.life 1 == 18]]

private def red2 : List Test := [
  p "Iron Fist, Living Weapon" { field := ["Iron Fist, Living Weapon"], hand := ["Giant Growth"] } [.cast "Giant Growth", .pick ["Iron Fist, Living Weapon"], .resolve, .use "Iron Fist, Living Weapon", .pick ["player 1"]]
    fun r => [r.life 1 == 15, r.tapped "Iron Fist, Living Weapon"],
  never <| p "Iron Fist and another player's creature" { field := ["Iron Fist, Living Weapon"], hand := ["Giant Growth"], theirs := ["Bear Cub"] }
    [.cast "Giant Growth", .pick ["Bear Cub"], .resolve, .use "Iron Fist, Living Weapon", .pick ["player 1"]] fun r => [r.life 1 == 20],
  never <| p "Iron Fist doesn't hit itself" { field := ["Iron Fist, Living Weapon"], hand := ["Snakeskin Veil"] }
    [.cast "Snakeskin Veil", .pick ["Iron Fist, Living Weapon"], .resolve, .use "Iron Fist, Living Weapon", .pick ["Iron Fist, Living Weapon"]] fun r => [r.life 0 + r.life 1 == 37],
  p "Jessica Jones, Private Eye" { field := ["Jessica Jones, Private Eye"], library := ["Opt", "Forest", "Bear Cub"] } [.use "Jessica Jones, Private Eye", .resolve, .play "Forest", .cast "Opt", .pick []]
    fun r => [landCount r == 16, yard r "Opt" == 1, r.counters "Jessica Jones, Private Eye" .stun == 1, r.tapped "Jessica Jones, Private Eye", inHand r "Bear Cub" == 1],
  never <| p "Jessica Jones, only this turn" { field := ["Jessica Jones, Private Eye"], library := ["Opt"] } ([.use "Jessica Jones, Private Eye"] ++ nextMain ++ [.cast "Opt"])
    fun r => [exiled r "Opt" == 1, r.counters "Jessica Jones, Private Eye" .stun == 0],
  p "K'un-Lun Warrior, a card" { field := ["Goldvein Pick"], hand := ["K'un-Lun Warrior", "Forest"] } [.cast "K'un-Lun Warrior", .yes, .pick ["mode 1"]] fun r => [yard r "Forest" == 1, r.handSize 0 == 1, onField r "Goldvein Pick" == 1],
  p "K'un-Lun Warrior, an artifact" { field := ["Goldvein Pick"], hand := ["K'un-Lun Warrior", "Forest"] } [.cast "K'un-Lun Warrior", .yes, .pick ["mode 0"]] fun r => [yard r "Goldvein Pick" == 1, r.handSize 0 == 2],
  p "Kree Sentinel" { field := ["Kree Sentinel"], hand := ["Kree Sentinel"], library := ["Island"] } [.use "Kree Sentinel", .pick ["Island"]] fun r => [r.has "Kree Sentinel" .reach, inHand r "Island" == 1, yard r "Kree Sentinel" == 1],
  p "Lightning Strike" { hand := ["Lightning Strike"] } [.cast "Lightning Strike", .pick ["player 1"]] fun r => [r.life 1 == 17],
  p "Loki Laufeyson" { field := ["Loki Laufeyson"], hand := ["Quick Study", "Burst Lightning", "Burst Lightning"], theirs := ["Bear Cub"] }
    [.use "Loki Laufeyson" 0, .resolve, .cast "Quick Study", .resolve, .cast "Burst Lightning", .no, .pick ["player 1"], .pick ["Bear Cub"], .resolve, .cast "Burst Lightning", .no, .pick ["player 1"]]
    -- the spell with mana value 3 isn't copied, the first small one is, the second isn't
    fun r => [r.handSize 0 == 2, r.life 1 == 16, yard r "Bear Cub" == 1],
  p "Loki Laufeyson, power-up" { hand := ["Loki Laufeyson"] } [.cast "Loki Laufeyson", .resolve, .use "Loki Laufeyson" 1] fun r => [r.pt "Loki Laufeyson" == some (4, 3), tappedLands r == 5],
  p "Machinesmith Automaton" { field := ["Machinesmith Automaton"], hand := ["Aerial Doombot", "Agents of HYDRA"] } [.cast "Aerial Doombot", .resolve, .cast "Agents of HYDRA"] fun r => [r.pt "Machinesmith Automaton" == some (3, 3), r.has "Machinesmith Automaton" .trample],
  p "Misty Knight, Hero for Hire" { field := ["Misty Knight, Hero for Hire"], hand := ["K'un-Lun Warrior", "Forest", "Island"] } [.cast "K'un-Lun Warrior", .yes, .pick ["mode 1"], .pick ["Forest"], .resolve, .use "Misty Knight, Hero for Hire", .pick ["Island"]]
    fun r => [r.handSize 0 == 3, r.game.players[0]!.graveyard.length == 2],
  p "Mjölnir, Hammer of Thor" { field := ["Thor, God of Thunder"], hand := ["Mjölnir, Hammer of Thor"], theirs := ["Serra Angel"] }
    [.cast "Mjölnir, Hammer of Thor", .pick ["player 1"], .pick ["Serra Angel"], .resolve, .use "Mjölnir, Hammer of Thor", .pick ["Thor, God of Thunder"], .attack ["Thor, God of Thunder"], .wait .endCombat]
    fun r => [yard r "Serra Angel" == 1, r.life 1 == 6, tappedLands r == 5],
  never <| p "Mjölnir and an unworthy creature" { field := ["Mjölnir, Hammer of Thor", "Loki Laufeyson"] } [.use "Mjölnir, Hammer of Thor", .pick ["Loki Laufeyson"]] fun r => [tappedLands r == 0],
  p "Mjölnir, thrown" { field := ["Bear Cub"], hand := ["Mjölnir, Hammer of Thor"], theirs := ["Savannah Lions", "Serra Angel"] } [.use "Mjölnir, Hammer of Thor"]
    fun r => [yard r "Bear Cub" == 1, yard r "Savannah Lions" == 1, damageOn r "Serra Angel" == [2], tappedLands r == 3, r.life 1 == 20],
  p "Photon Blast Barrage" { hand := ["Photon Blast Barrage"], theirs := ["Bear Cub", "Savannah Lions"] } [.cast "Photon Blast Barrage", .num 2, .pick ["Bear Cub"], .pick ["Savannah Lions"], .pick ["Bear Cub"]]
    fun r => [yard r "Bear Cub" == 1, yard r "Savannah Lions" == 1, tappedLands r == 4],
  p "Quicksilver, Brash Blur" { hand := ["Quicksilver, Brash Blur"] } [.cast "Quicksilver, Brash Blur", .resolve, .use "Quicksilver, Brash Blur", .attack ["Quicksilver, Brash Blur"], .wait .endCombat]
    fun r => [r.life 1 == 16, r.pt "Quicksilver, Brash Blur" == some (2, 2), tappedLands r == 5],
  { name := "Quicksilver begins the game on the battlefield"
    start := fun _ => Game.start [(List.replicate 40 (c "Quicksilver, Brash Blur"), []), (List.replicate 40 (c "Forest"), [])]
    script := [[.no, .pick ["Quicksilver, Brash Blur"], .wait .upkeep], [.no, .wait .upkeep]]
    checks := fun r => [("on the battlefield", onField r "Quicksilver, Brash Blur" == 1)] },
  p "Red Hulk" { field := ["Red Hulk"], hand := ["Burst Lightning"] } [.cast "Burst Lightning", .no, .pick ["Red Hulk"], .pick ["player 1"]] (fun r => [r.pt "Red Hulk" == some (8, 9), r.life 1 == 18]) (fix := withCounters "Red Hulk" .p1p1 1),
  p "Red Hulk, two sources at once" { field := ["Red Hulk"], theirs := ["Bear Cub", "Savannah Lions"] } [.attack ["Red Hulk"], .pick ["player 1"], .wait .main2]
    (fun r => [r.pt "Red Hulk" == some (7, 8), r.life 1 == 19]) [.block [("Bear Cub", "Red Hulk"), ("Savannah Lions", "Red Hulk")]],
  p "Repulsor Blast" { hand := ["Repulsor Blast"], theirs := ["Serra Angel"] } [.cast "Repulsor Blast", .pick ["Serra Angel"]] fun r => [yard r "Serra Angel" == 1, r.life 1 == 20],
  p "Repulsor Blast with teamwork" { field := ["Bear Cub"], hand := ["Repulsor Blast"], theirs := ["Serra Angel"] } [.cast "Repulsor Blast", .yes, .pick ["Serra Angel"], .pick ["Bear Cub"]] fun r => [yard r "Serra Angel" == 1, r.life 1 == 18],
  p "The Scarlet Witch" { field := ["The Scarlet Witch"], hand := ["Repulsor Blast", "Quick Study"], theirs := ["Serra Angel"] } [.cast "Repulsor Blast", .no, .pick ["Serra Angel"], .resolve, .cast "Quick Study"]
    fun r => [yard r "Serra Angel" == 1, tappedLands r == 5],
  p "Speed, Young Avenger" { field := ["Speed, Young Avenger"], hand := ["Opt"], theirs := ["Bear Cub", "Volcanic Villain"] } [.cast "Opt", .yes, .pick ["Speed, Young Avenger"]]
    fun r => [!canBlock r "Bear Cub" "Speed, Young Avenger", canBlock r "Volcanic Villain" "Speed, Young Avenger", tappedLands r == 2],
  p "Speed, not paid" { field := ["Speed, Young Avenger"], hand := ["Opt"], theirs := ["Bear Cub"] } [.cast "Opt", .no] fun r => [canBlock r "Bear Cub" "Speed, Young Avenger"],
  p "Stark Industries Executive" { field := ["Stark Industries Executive"] } [.use "Stark Industries Executive"] fun r => [onField r "Treasure" == 1, !r.tapped "Treasure", tappedLands r == 2],
  p "Super Speed" { hand := ["Bear Cub", "Super Speed"] } [.cast "Bear Cub", .resolve, .cast "Super Speed", .pick ["Bear Cub"], .resolve, .attack ["Bear Cub"], .wait .endCombat] fun r => [r.life 1 == 17, r.has "Bear Cub" .firstStrike],
  p "Super Speed on the next turn" { field := ["Bear Cub"], hand := ["Super Speed"] } [.cast "Super Speed", .pick ["Bear Cub"], .wait .endStep, .wait .upkeep] fun r => [!r.has "Bear Cub" .firstStrike, r.has "Bear Cub" .haste, r.pt "Bear Cub" == some (3, 2)],
  p "Team Tactics" { field := ["Bear Cub"], hand := ["Team Tactics"] } [.attack ["Bear Cub"], .wait .declareBlockers, .cast "Team Tactics", .pick ["Bear Cub"], .wait .endCombat] fun r => [r.life 1 == 16, !r.has "Bear Cub" .trample],
  p "Team Tactics with teamwork" { field := ["Fire Elemental", "Savannah Lions"], hand := ["Team Tactics"], theirs := ["Bear Cub"] }
    [.attack ["Fire Elemental"], .wait .declareBlockers, .cast "Team Tactics", .yes, .pick ["Fire Elemental"], .pick ["Savannah Lions"], .num 3, .wait .endCombat]
    (fun r => [r.life 1 == 12, r.tapped "Savannah Lions"]) [.block [("Bear Cub", "Fire Elemental")]]]

private def red3 : List Test := [
  p "Thor, God of Thunder" { hand := ["Thor, God of Thunder"], yard := ["Quick Study", "Bear Cub"] } [.cast "Thor, God of Thunder", .pick ["Quick Study"], .resolve, .cast "Quick Study", .pick ["player 1"]]
    fun r => [r.handSize 0 == 2, r.life 1 == 17, r.has "Thor, God of Thunder" .flying],
  p "Truck Toss" { hand := ["Truck Toss"], theirs := ["Serra Angel"] } [.cast "Truck Toss", .pick ["Serra Angel"]] fun r => [yard r "Serra Angel" == 1, tappedLands r == 4],
  p "Truck Toss with a Vehicle" { field := ["S.H.I.E.L.D. Flying Car"], hand := ["Truck Toss"] } [.cast "Truck Toss", .pick ["player 1"]] fun r => [r.life 1 == 16, tappedLands r == 2],
  p "Vision of Love, an artifact" { field := ["Goldvein Pick"], hand := ["Vision of Love", "Forest"] } [.cast "Vision of Love", .yes, .pick ["mode 0"]] fun r => [yard r "Goldvein Pick" == 1, r.handSize 0 == 3],
  p "Vision of Love, a card" { hand := ["Vision of Love", "Forest"] } [.cast "Vision of Love", .yes, .pick ["mode 1"]] fun r => [yard r "Forest" == 1, r.handSize 0 == 2],
  p "Vision of Love, nothing" { hand := ["Vision of Love", "Forest"] } [.cast "Vision of Love", .no] fun r => [r.handSize 0 == 1],
  p "Volcanic Villain" { hand := ["Volcanic Villain"] } [.cast "Volcanic Villain", .resolve, .use "Volcanic Villain", .attack ["Volcanic Villain"], .wait .endCombat] fun r => [r.life 1 == 15, tappedLands r == 6],
  p "Wonder Man, Hollywood Hero" { field := ["Wonder Man, Hollywood Hero", "Mountain"] } [.use "Wonder Man, Hollywood Hero", .resolve, .use "Wonder Man, Hollywood Hero"] fun r => [r.pt "Wonder Man, Hollywood Hero" == some (8, 8), tappedLands r == 14],
  never <| p "Wonder Man, not a third time" { field := ["Wonder Man, Hollywood Hero", "Serpent Specialist"] } [.use "Serpent Specialist", .resolve, .use "Serpent Specialist", .resolve, .use "Serpent Specialist"]
    fun r => [r.pt "Serpent Specialist" == some (5, 5)]]

/-- Awkward cases.  There are no published rulings for this set, so these follow from the rules named. -/
private def rulings : List Test := [
  p "Ruling: Red Hulk is dead before the counter comes" { field := ["Red Hulk"], theirs := ["Savage Land Dinosaur"] } [.attack ["Red Hulk"], .wait .main2] -- 603.12
    (fun r => [yard r "Red Hulk" == 1, yard r "Savage Land Dinosaur" == 1, r.life 1 == 20]) [.block [("Savage Land Dinosaur", "Red Hulk")]],
  p "Ruling: no damage isn't increased" { field := ["Hawkeye, Young Avenger", "Aegis Turtle"], hand := ["HULK SMASH!"], theirs := ["Savannah Lions"] } [.cast "HULK SMASH!", .pick ["mode 1"], .pick ["Aegis Turtle"], .pick ["Savannah Lions"]] -- 120.8, 614.7a
    fun r => [onField r "Savannah Lions" == 1, damageOn r "Savannah Lions" == [0]],
  p "Ruling: divided damage is increased for each" { field := ["Hawkeye, Young Avenger", "Death to Our Enemies"], hand := ["Opt"], theirs := ["Serra Angel"] } [.cast "Opt", .pick ["Serra Angel", "player 1"], .num 2] -- 601.2d, 614.1
    (fun r => [yard r "Serra Angel" == 1, r.life 1 == 13]) (fix := withCounters "Death to Our Enemies" (.named "plan") 3),
  p "Ruling: Loki's power after Loki is gone" { field := ["Loki Laufeyson"], hand := ["Hero's Downfall", "Burst Lightning"] } -- 603.7, 608.2h
    [.use "Loki Laufeyson" 0, .resolve, .cast "Hero's Downfall", .pick ["Loki Laufeyson"], .resolve, .cast "Burst Lightning", .no, .pick ["player 1"], .pick ["player 1"]] fun r => [yard r "Loki Laufeyson" == 1, r.life 1 == 16],
  p "Ruling: copies of a spell that was countered" { hand := ["Photon Blast Barrage"], theirs := ["Bear Cub", "Savannah Lions"], theirHand := ["Negate"] } [.cast "Photon Blast Barrage", .num 2, .pick ["Bear Cub"], .pick ["Savannah Lions"], .pick ["Savannah Lions"]] -- 113.7a, 608.2h
    (fun r => [yard r "Savannah Lions" == 1, damageOn r "Bear Cub" == [0], yard r "Photon Blast Barrage" == 1, yard r "Negate" == 1]) [.cast "Negate", .pick ["Photon Blast Barrage"]],
  p "Ruling: colored mana isn't saved" { field := ["The Scarlet Witch", "S.H.I.E.L.D. Flying Car"], hand := ["Truck Toss"] } [.cast "Truck Toss", .pick ["player 1"]] fun r => [r.life 1 == 16, tappedLands r == 2], -- 118.7a
  p "Ruling: a power-up ability for nothing" { field := ["Hulk, Gamma Goliath"], hand := ["Volcanic Villain"] } [.cast "Volcanic Villain", .resolve, .use "Volcanic Villain"] fun r => [r.pt "Volcanic Villain" == some (5, 4), tappedLands r == 3], -- 702.193b, 601.2f
  p "Ruling: the copy was cast with teamwork too" { field := ["Fin Fang Foom", "Fire Elemental"], hand := ["HULK SMASH!"], theirs := ["Goldvein Pick", "Futurist Forge", "Serra Angel", "Bear Cub"] } -- 707.10
    [.cast "HULK SMASH!", .yes, .pick ["mode 0", "mode 1"], .pick ["Goldvein Pick"], .pick ["Fire Elemental"], .pick ["Serra Angel"], .pick ["Fire Elemental"], .pick ["Futurist Forge"], .pick ["Fire Elemental"], .pick ["Bear Cub"]]
    fun r => [yard r "Goldvein Pick" == 1, yard r "Futurist Forge" == 1, yard r "Serra Angel" == 1, yard r "Bear Cub" == 1, r.pt "Fin Fang Foom" == some (5, 7)],
  p "Ruling: first twice as much, then two more" { field := ["Thor, God of Thunder", "Hawkeye, Young Avenger", "Mjölnir, Hammer of Thor"], hand := ["Quick Study"] } -- 616.1
    [.use "Mjölnir, Hammer of Thor", .pick ["Thor, God of Thunder"], .resolve, .cast "Quick Study", .pick ["player 1"]] (fun r => [r.life 1 == 12]) [.pick ["Mjölnir, Hammer of Thor"]],
  p "Ruling: first two more, then twice as much" { field := ["Thor, God of Thunder", "Hawkeye, Young Avenger", "Mjölnir, Hammer of Thor"], hand := ["Quick Study"] } -- 616.1
    [.use "Mjölnir, Hammer of Thor", .pick ["Thor, God of Thunder"], .resolve, .cast "Quick Study", .pick ["player 1"]] (fun r => [r.life 1 == 10]) [.pick ["Hawkeye, Young Avenger"]],
  -- 603.4
  p "Ruling: Human Torch without the other Hero in the end" { field := ["Human Torch, Johnny Storm", "Hero in Training"], hand := ["Opt", "Stab"] } [.cast "Opt", .pick [], .cast "Stab", .pick ["Hero in Training"]] fun r => [r.life 1 == 20, yard r "Hero in Training" == 1]]

def red : List Test := red1 ++ red2 ++ red3 ++ rulings

end MTG.Test.MSH
