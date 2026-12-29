import MTG.Test.TRK.Helpers

/-! # Scenarios for Star Trek: black cards -/

namespace MTG.Test.TRK
open MTG.Cards

private def first : List Test := [
  p "Armus, Skin of Evil" { field := ["Armus, Skin of Evil"], theirHand := ["Opt", "Stab", "Forest"] } [.wait .endStep]
    (fun r => [r.handSize 1 == 1, inHand r "Stab" 1 == 1, r.has "Armus, Skin of Evil" .menace]) [.pick ["Opt", "Forest"]],
  p "Armus from hand" { hand := ["Armus, Skin of Evil"], theirs := ["Serra Angel"] } [.use "Armus, Skin of Evil", .pick ["Serra Angel"]]
    fun r => [yard r "Serra Angel" == 1, yard r "Armus, Skin of Evil" == 1, tappedLands r == 3],
  p "Assault Drone" { field := ["Assault Drone", "Vexing Drone", "Bear Cub"] } []
    fun r => [r.pt "Assault Drone" == some (3, 4), r.pt "Vexing Drone" == some (3, 2), r.pt "Bear Cub" == some (2, 2)],
  p "Automated Warfare System" { field := ["Automated Warfare System", "Goldvein Pick"] }
    [.attack ["Automated Warfare System"], .yes, .pick ["Goldvein Pick"], .wait .main2]
    fun r => [yard r "Goldvein Pick" == 1, r.handSize 0 == 1, r.life 1 == 18, r.has "Automated Warfare System" .flying],
  p "Automated Warfare System declined" { field := ["Automated Warfare System", "Goldvein Pick"] } [.attack ["Automated Warfare System"], .no, .wait .main2]
    fun r => [onField r "Goldvein Pick" == 1, r.handSize 0 == 0],
  p "Bat'leth" { field := ["Bear Cub"], hand := ["Bat'leth"], theirs := ["Serra Angel"] }
    [.cast "Bat'leth", .pick ["Serra Angel"], .resolve, .use "Bat'leth", .pick ["Bear Cub"]]
    fun r => [r.pt "Serra Angel" == some (2, 2), r.pt "Bear Cub" == some (4, 2), tappedLands r == 5],
  p "Battle-Scarred Survivalist" { field := ["Battle-Scarred Survivalist", "Bear Cub"], hand := ["Stab", "Stab"], theirs := ["Savannah Lions"] }
    [.cast "Stab", .pick ["Savannah Lions"], .resolve, .cast "Stab", .pick ["Bear Cub"]]
    fun r => [r.pt "Battle-Scarred Survivalist" == some (2, 2), r.has "Battle-Scarred Survivalist" .menace],
  p "Blastoneuron" { hand := ["Blastoneuron"], yard := ["Assembly Specialist", "Serra Angel"] } [.cast "Blastoneuron", .pick ["Assembly Specialist"]]
    fun r => [onField r "Assembly Specialist" == 1, onField r "Borg" == 1, exiled r "Assembly Specialist" == 1, r.has "Assembly Specialist" .haste,
      r.life 0 == 21, r.life 1 == 19, r.has "Blastoneuron" .flying],
  p "Blastoneuron at the end" { hand := ["Blastoneuron"], yard := ["Assembly Specialist"] } [.cast "Blastoneuron", .wait .endStep]
    fun r => [onField r "Assembly Specialist" == 0, onField r "Borg" == 1],
  cant <| p "Blastoneuron and a large card" { hand := ["Blastoneuron"], yard := ["Serra Angel"] } [.cast "Blastoneuron", .pick ["Serra Angel"]]
    fun r => [yard r "Serra Angel" == 1, onField r "Blastoneuron" == 1],
  p "Cha'DIch Investigator" { hand := ["Cha'DIch Investigator"] } [.cast "Cha'DIch Investigator", .resolve, .attack ["Klingon Warrior"], .wait .main2]
    fun r => [r.pt "Klingon Warrior" == some (2, 1), r.life 1 == 18],
  p "Collation Trimatrix" { field := ["Vexing Drone", "Vexing Drone"], hand := ["Collation Trimatrix"] }
    [.cast "Collation Trimatrix", .resolve, .use "Collation Trimatrix"] fun r => [r.handSize 0 == 1, r.life 0 == 19, r.tapped "Collation Trimatrix"],
  cant <| p "Collation Trimatrix with too few" { field := ["Collation Trimatrix", "Vexing Drone", "Bear Cub"] } [.use "Collation Trimatrix"]
    fun r => [r.life 0 == 20, !r.tapped "Bear Cub"],
  p "Collective Drone" { field := ["Collective Drone", "Vexing Drone", "Bear Cub", "Goldvein Pick"], theirs := ["Vexing Drone"] } []
    fun r => [r.pt "Collective Drone" == some (2, 2)],
  p "Commander Raffi Musiker, exile" { hand := ["Commander Raffi Musiker"], theirYard := ["Opt"] }
    [.cast "Commander Raffi Musiker", .pick ["mode 0"], .pick ["Opt"]] fun r => [exiled r "Opt" == 1, r.life 0 == 22],
  p "Commander Raffi Musiker, no target" { hand := ["Commander Raffi Musiker"], theirYard := ["Opt"] }
    [.cast "Commander Raffi Musiker", .pick ["mode 0"], .pick []] fun r => [yard r "Opt" == 1, r.life 0 == 22],
  p "Commander Raffi Musiker, Clue" { hand := ["Commander Raffi Musiker"] } [.cast "Commander Raffi Musiker", .pick ["mode 1"]]
    fun r => [onField r "Clue" == 1, r.life 0 == 18],
  p "D'Ghor Bloodletter, smaller" { field := ["Bear Cub"], hand := ["D'Ghor Bloodletter"], theirs := ["Savannah Lions", "Serra Angel"] }
    [.cast "D'Ghor Bloodletter", .pick ["mode 0"]]
    fun r => [yard r "Savannah Lions" == 1, r.pt "Bear Cub" == some (1, 1), r.pt "Serra Angel" == some (3, 3), r.pt "D'Ghor Bloodletter" == some (2, 2)],
  p "D'Ghor Bloodletter, sacrifice" { field := ["Bear Cub"], hand := ["D'Ghor Bloodletter"], theirs := ["Savannah Lions", "Serra Angel"] }
    [.cast "D'Ghor Bloodletter", .pick ["mode 1"], .pick ["Bear Cub"]]
    (fun r => [yard r "Savannah Lions" == 1, yard r "Bear Cub" == 1, onField r "Serra Angel" == 1, onField r "D'Ghor Bloodletter" == 1]) [.pick ["Savannah Lions"]],
  p "Death Is Irrelevant" { field := ["Death Is Irrelevant", "Vexing Drone", "Bear Cub"], hand := ["Day of Judgment"], theirYard := ["Serra Angel"] }
    [.cast "Day of Judgment", .resolve, .wait .endStep, .pick ["Serra Angel"]]
    fun r => [onField r "Vexing Drone" == 1, yard r "Bear Cub" == 1, controls r 0 "Serra Angel" == 1, r.pt "Serra Angel" == some (5, 5),
      hasType r "Serra Angel" .borg, !hasType r "Serra Angel" .angel, isType r "Serra Angel" .artifact, r.has "Serra Angel" .indestructible],
  p "The Destruction of Praxis" { field := ["Serra Angel", "Darksteel Colossus"], hand := ["The Destruction of Praxis"], theirs := ["Bear Cub"] }
    [.cast "The Destruction of Praxis"]
    fun r => [yard r "Serra Angel" == 1, yard r "Bear Cub" == 1, r.pt "Darksteel Colossus" == some (6, 6), onField r "Klingon Warrior" == 0],
  p "The Destruction of Praxis with six worlds" { field := ["Darksteel Colossus", "Bajor"], hand := ["The Destruction of Praxis"] }
    [.cast "The Destruction of Praxis"] fun r => [r.pt "Darksteel Colossus" == some (5, 5), pts r "Klingon Warrior" == [(some 2, some 1), (some 2, some 1)]],
  p "De-evolve" { field := ["Bear Cub"], hand := ["De-evolve"], theirs := ["Serra Angel"] } [.cast "De-evolve", .pick ["Serra Angel"], .wait .endStep, .wait .draw]
    fun r => [r.pt "Serra Angel" == some (0, 4), hasType r "Serra Angel" .salamander, !hasType r "Serra Angel" .angel, !canBlock r "Serra Angel" "Bear Cub"],
  p "De-evolve, threshold" { hand := ["De-evolve"], yard := only ["Opt"] 7, theirs := ["Serra Angel"] }
    [.cast "De-evolve", .pick ["Serra Angel"], .wait .endStep, .wait .draw] fun r => [exiled r "Serra Angel" == 1, yard r "De-evolve" == 1],
  p "Eject the Warp Core" { hand := ["Eject the Warp Core"], field := ["Goldvein Pick"], theirs := ["Serra Angel"] }
    [.cast "Eject the Warp Core", .no, .pick ["Serra Angel"]] fun r => [r.pt "Serra Angel" == some (2, 2), onField r "Goldvein Pick" == 1],
  p "Eject the Warp Core with kicker" { hand := ["Eject the Warp Core"], field := ["Goldvein Pick"], theirs := ["Darksteel Colossus"] }
    [.cast "Eject the Warp Core", .yes, .pick ["Darksteel Colossus"], .pick ["Goldvein Pick"]]
    fun r => [r.pt "Darksteel Colossus" == some (5, 5), yard r "Goldvein Pick" == 1],
  p "Elim Garak, Simple Tailor" { field := ["Elim Garak, Simple Tailor"], hand := ["Command Decision", "Opt"] }
    [.cast "Command Decision", .pick ["mode 1"], .resolve, .cast "Opt"] fun r => [r.life 1 == 18, r.life 0 == 22, r.has "Elim Garak, Simple Tailor" .menace],
  p "Fugitive Listener" { hand := ["Fugitive Listener"], theirHand := ["Opt", "Stab"] } [.cast "Fugitive Listener"]
    (fun r => [yard r "Stab" == 1, r.handSize 1 == 1]) [.pick ["Stab"]],
  p "Gabriel Lorca, Mirror Menace" { yard := ["Gabriel Lorca, Mirror Menace"], hand := ["Command Decision"] }
    [.cast "Command Decision", .pick ["mode 1"], .yes] fun r => [inHand r "Gabriel Lorca, Mirror Menace" == 1, tappedLands r == 3],
  p "Gabriel Lorca stays" { yard := ["Gabriel Lorca, Mirror Menace"], field := ["Gabriel Lorca, Mirror Menace"], hand := ["Command Decision"] }
    [.cast "Command Decision", .pick ["mode 1"], .no]
    fun r => [yard r "Gabriel Lorca, Mirror Menace" == 1, onField r "Gabriel Lorca, Mirror Menace" == 1, r.has "Gabriel Lorca, Mirror Menace" .menace, tappedLands r == 2] ]

private def second : List Test := [
  p "General Chang, Cold Warrior" { field := ["General Chang, Cold Warrior", "Cha'DIch Investigator", "Bear Cub"], theirs := ["Dahar Master"] }
    [.use "General Chang, Cold Warrior", .pick ["Bear Cub"]]
    fun r => [yard r "Bear Cub" == 1, r.pt "General Chang, Cold Warrior" == some (2, 3), r.pt "Cha'DIch Investigator" == some (5, 5), r.pt "Dahar Master" == some (4, 3)],
  p "Georgiou, Terran Emperor" { field := ["Georgiou, Terran Emperor"], life := 3 } [.wait .endStep]
    fun r => [r.life 0 == 0, r.game.outcome.isNone, onField r "Officer" == 10, r.handSize 0 == 1],
  p "Georgiou with life left" { field := ["Georgiou, Terran Emperor"], life := 4 } [.wait .endStep] fun r => [r.life 0 == 1, onField r "Officer" == 0, r.handSize 0 == 1],
  p "A Good Day to Die" { hand := ["A Good Day to Die", "Stab"], theirs := ["Bear Cub"] }
    [.cast "A Good Day to Die", .pick ["Bear Cub"], .resolve, .cast "Stab", .pick ["Bear Cub"]] fun r => [r.handSize 0 == 1, yard r "Bear Cub" == 1],
  p "A good day to live" { field := ["Bear Cub"], hand := ["A Good Day to Die"] } [.cast "A Good Day to Die", .pick ["Bear Cub"]] fun r => [r.pt "Bear Cub" == some (4, 2), r.handSize 0 == 0],
  p "Grand Nagus Zek" { field := ["Grand Nagus Zek", "Bear Cub"], hand := ["Stab", "Stab"], theirs := ["Savannah Lions"] }
    [.cast "Stab", .pick ["Savannah Lions"], .resolve, .cast "Stab", .pick ["Bear Cub"]] fun r => [onField r "Treasure" == 1, r.pt "Grand Nagus Zek" == some (2, 2)],
  p "Gul Dukat, Colonial Prefect" { field := ["Gul Dukat, Colonial Prefect"], hand := ["Burst Lightning"] }
    [.cast "Burst Lightning", .no, .pick ["player 1"], .wait .endStep] fun r => [r.life 1 == 16, r.life 0 == 22, r.has "Gul Dukat, Colonial Prefect" .menace],
  p "Gul Dukat on the other player's turn" { field := ["Gul Dukat, Colonial Prefect"], theirHand := ["Burst Lightning"] } [.wait .endStep, .wait .upkeep, .wait .endStep]
    (fun r => [r.life 1 == 16, r.life 0 == 22]) [.wait .main1 true, .cast "Burst Lightning", .no, .pick ["player 1"]],
  -- each of them loses their own number again, and the total is gained
  t "Gul Dukat and two opponents" [{ field := rainbow ++ [c "Gul Dukat, Colonial Prefect"], hand := [c "Burst Lightning", c "Burst Lightning"] }, {}, {}]
    [[.cast "Burst Lightning", .no, .pick ["player 1"], .resolve, .cast "Burst Lightning", .no, .pick ["player 2"], .wait .cleanup]]
    fun r => [("first", r.life 1 == 16), ("second", r.life 2 == 16), ("gained", r.life 0 == 24)],
  p "He's Dead, Jim" { hand := ["He's Dead, Jim"], theirs := ["Serra Angel"], library := ["Opt"] } [.cast "He's Dead, Jim", .pick ["Serra Angel"], .pick ["Opt"]]
    fun r => [yard r "Serra Angel" == 1, yard r "Opt" == 1],
  p "Hive Mind Coprocessor" { field := ["Hive Mind Coprocessor", "Vexing Drone"] } [.attack ["Hive Mind Coprocessor", "Vexing Drone"], .yes, .no, .wait .main2]
    fun r => [r.life 1 == 14, r.life 0 == 19, r.handSize 0 == 1],
  p "Impossible Choice, separation" { hand := ["Impossible Choice"], theirs := ["Serra Angel"] } [.cast "Impossible Choice", .pick ["mode 0"], .pick ["Serra Angel"]]
    fun r => [yard r "Serra Angel" == 1, controls r 1 "Officer" == 2],
  p "Impossible Choice, cards" { hand := ["Impossible Choice"] } [.cast "Impossible Choice", .pick ["mode 1"]] fun r => [r.handSize 0 == 2, r.life 0 == 18, r.life 1 == 18],
  p "In the Pale Moonlight" { field := ["Bear Cub"], hand := ["In the Pale Moonlight"], theirs := ["Savannah Lions", "Serra Angel"] }
    ([.cast "In the Pale Moonlight"] ++ nextMain ++ nextMain ++ [.yes, .pick ["Clue"]])
    (fun r => [yard r "Savannah Lions" == 1, onField r "Serra Angel" == 1, onField r "Clue" == 0, onField r "Romulan" == 2, onField r "Bear Cub" == 1,
      yard r "In the Pale Moonlight" == 1]) [.pick ["Savannah Lions"]],
  p "In the Pale Moonlight without a sacrifice" { hand := ["In the Pale Moonlight"], theirs := ["Bear Cub"] }
    ([.cast "In the Pale Moonlight"] ++ nextMain ++ nextMain ++ [.no]) fun r => [onField r "Clue" == 1, onField r "Romulan" == 0, yard r "Bear Cub" == 1],
  p "Kai Winn, Faithless Leader" { hand := ["Kai Winn, Faithless Leader", "Opt"], theirHand := ["Opt", "Stab"] }
    [.cast "Kai Winn, Faithless Leader", .pick ["Opt"], .resolve, .cast "Opt"] (fun r => [r.life 1 == 17, r.life 0 == 20])
    [.once "Kai Winn, Faithless Leader", .cast "Opt", .resolve, .cast "Stab", .pick ["Kai Winn, Faithless Leader"]],
  p "Kai Winn and an ability" { hand := ["Kai Winn, Faithless Leader"], theirs := ["Timid Shieldbearer"] }
    [.cast "Kai Winn, Faithless Leader", .pick ["Timid Shieldbearer"], .wait .main2] (fun r => [r.life 1 == 17]) [.once "Kai Winn, Faithless Leader", .use "Timid Shieldbearer"],
  p "Khan, Vengeful Heart" { field := ["Goldvein Pick"], hand := ["Khan, Vengeful Heart"] } [.cast "Khan, Vengeful Heart", .yes, .pick ["Goldvein Pick"]]
    fun r => [r.handSize 0 == 2, yard r "Goldvein Pick" == 1],
  p "Khan returns from exile" { field := ["Khan, Vengeful Heart"], hand := ["70,000 Light-Years from Home"] }
    [.cast "70,000 Light-Years from Home", .pick ["Khan, Vengeful Heart"], .no, .resolve, .cast "Khan, Vengeful Heart"]
    fun r => [onField r "Khan, Vengeful Heart" == 1, exiled r "Khan, Vengeful Heart" == 0, tappedLands r == 6, r.handSize 0 == 0],
  p "Obsidian Order Operative" { field := ["Obsidian Order Operative"], hand := ["Command Decision"] } [.cast "Command Decision", .pick ["mode 1"]]
    fun r => [r.life 1 == 19, r.life 0 == 21],
  p "Organic Avulsion Unit" { field := ["Organic Avulsion Unit", "Vexing Drone", "Bear Cub"] } [.use "Organic Avulsion Unit"]
    fun r => [r.has "Organic Avulsion Unit" .menace, r.has "Vexing Drone" .menace, !r.has "Bear Cub" .menace],
  p "Overflow Submatrix" { field := ["Overflow Submatrix"], yard := ["Assembly Specialist"], hand := ["Stab"] }
    [.cast "Assembly Specialist", .resolve, .cast "Stab", .pick ["Assembly Specialist"]]
    fun r => [exiled r "Assembly Specialist" == 1, onField r "Borg" == 1],
  p "Overflow Submatrix, one each turn" { field := ["Overflow Submatrix"], yard := ["Assembly Specialist", "Command Subadjunct"] }
    [.cast "Assembly Specialist", .resolve, .cast "Command Subadjunct"]
    fun r => [r.counters "Assembly Specialist" .finality == 1, r.counters "Command Subadjunct" .finality == 1, r.game.turn == 7],
  cant <| p "Overflow Submatrix and another card" { field := ["Overflow Submatrix"], yard := ["Bear Cub", "Goldvein Pick"], noLands := true }
    [.cast "Goldvein Pick"] fun r => [yard r "Goldvein Pick" == 1],
  p "Pattern Buffer Preservation" { hand := ["Pattern Buffer Preservation"], library := ["Opt", "Stab", "Forest"] } [.cast "Pattern Buffer Preservation", .pick ["Stab"]]
    fun r => [inHand r "Stab" == 1, yard r "Opt" == 1, onTop r 1 == ["Forest"]],
  p "Pattern Buffer Preservation, beam me up" { field := ["Bear Cub"], yard := ["Pattern Buffer Preservation"], library := ["Opt", "Stab"] }
    [.cast "Pattern Buffer Preservation", .pick ["Bear Cub"], .pick ["Opt"]]
    fun r => [inHand r "Opt" == 1, yard r "Stab" == 1, inHand r "Bear Cub" == 1, exiled r "Pattern Buffer Preservation" == 1, tappedLands r == 2],
  p "Relentless Drednok" { field := ["Relentless Drednok"] } [.attack ["Relentless Drednok"], .wait .main2] fun r => [r.life 0 == 21, r.life 1 == 19],
  p "Relentless Drednok in the graveyard" { yard := ["Relentless Drednok"] } [.use "Relentless Drednok"]
    fun r => [exiled r "Relentless Drednok" == 1, r.handSize 0 == 1, r.life 0 == 19, tappedLands r == 3] ]

private def third : List Test := [
  p "Resistance Is Futile destroys" { hand := ["Resistance Is Futile"], theirs := ["Serra Angel", "Diamond Mare"] }
    [.cast "Resistance Is Futile", .pick ["mode 0"], .pick ["Serra Angel"]] fun r => [yard r "Serra Angel" == 1],
  cant <| p "Resistance Is Futile and an artifact creature" { hand := ["Resistance Is Futile"], theirs := ["Bear Cub", "Diamond Mare"] }
    [.cast "Resistance Is Futile", .pick ["mode 0"], .pick ["Diamond Mare"]] fun r => [onField r "Diamond Mare" == 1],
  p "Resistance Is Futile returns" { hand := ["Resistance Is Futile"], yard := ["Vexing Drone", "Darksteel Colossus"], theirs := ["Serra Angel"] }
    [.cast "Resistance Is Futile", .pick ["mode 1"], .pick ["Vexing Drone"], .pick ["Serra Angel"]] fun r => [onField r "Vexing Drone" == 1, r.tapped "Serra Angel"],
  p "Rogue Artificial Intelligence, life" { hand := ["Rogue Artificial Intelligence"] } [.cast "Rogue Artificial Intelligence", .pick ["mode 0"]] fun r => [r.life 0 == 23],
  p "Rogue Artificial Intelligence, surveil" { hand := ["Rogue Artificial Intelligence"], library := ["Opt", "Stab"] }
    [.cast "Rogue Artificial Intelligence", .pick ["mode 1"], .pick ["Stab"]] fun r => [yard r "Stab" == 1, onTop r 1 == ["Opt"], r.life 0 == 20],
  p "Rogue Artificial Intelligence, landcycling" { hand := ["Rogue Artificial Intelligence"], library := ["Opt", "Swamp"] }
    [.use "Rogue Artificial Intelligence", .pick ["Swamp"]] fun r => [inHand r "Swamp" == 1, yard r "Rogue Artificial Intelligence" == 1],
  p "Salt Vampire" { hand := ["Salt Vampire"], theirHand := ["Opt", "Forest"], theirLibrary := ["Stab"] } [.cast "Salt Vampire", .pick ["Opt"]]
    fun r => [exiled r "Opt" == 1, inHand r "Stab" 1 == 1, r.handSize 1 == 2, r.has "Salt Vampire" .lifelink],
  p "Salt Vampire chooses nothing" { hand := ["Salt Vampire"], theirHand := ["Opt", "Forest"] } [.cast "Salt Vampire", .pick []]
    fun r => [exiled r "Opt" == 0, r.handSize 1 == 2, (r.seenBy 0 .hand 1).contains "Forest"],
  p "Sela, Tal Shiar Paradox" { field := ["Sela, Tal Shiar Paradox"], yard := ["Opt"] } [.attack ["Sela, Tal Shiar Paradox"], .pick ["Opt"], .wait .main2]
    fun r => [exiled r "Opt" == 1, onField r "Romulan" == 1, r.tapped "Romulan", r.pt "Romulan" == some (2, 2)],
  p "Sela and the other graveyard" { field := ["Sela, Tal Shiar Paradox"], theirYard := ["Opt"] } [.attack ["Sela, Tal Shiar Paradox"], .pick ["Opt"], .wait .main2]
    fun r => [exiled r "Opt" == 1, onField r "Romulan" == 0],
  p "Storied Veteran from hand" { hand := ["Storied Veteran"], theirs := ["Bear Cub"] } [.cast "Storied Veteran"]
    fun r => [r.counters "Storied Veteran" .finality == 0, !canBlock r "Storied Veteran" "Bear Cub"],
  p "Storied Veteran from the graveyard" { yard := ["Storied Veteran"], hand := ["Stab"] } [.cast "Storied Veteran", .resolve]
    fun r => [r.counters "Storied Veteran" .finality == 1],
  p "Storied Veteran's story ends" { yard := ["Storied Veteran"], hand := ["Stab"] } [.cast "Storied Veteran", .resolve, .cast "Stab", .pick ["Storied Veteran"]]
    fun r => [exiled r "Storied Veteran" == 1],
  p "Stray from History, past" { hand := ["Stray from History"], yard := ["Bear Cub", "Oberth-Class Starship", "Opt"] }
    [.cast "Stray from History", .pick ["mode 0"], .pick ["Bear Cub", "Oberth-Class Starship"]] fun r => [inHand r "Bear Cub" == 1, inHand r "Oberth-Class Starship" == 1, yard r "Opt" == 1],
  p "Stray from History, timeline" { hand := ["Stray from History"], theirHand := ["Forest", "Opt"] } [.cast "Stray from History", .pick ["mode 1"], .pick ["Opt"]]
    fun r => [exiled r "Opt" == 1, inHand r "Forest" 1 == 1],
  p "Tal Shiar Operative, deathtouch" { field := ["Tal Shiar Operative"], theirs := ["Serra Angel"] }
    [.attack ["Tal Shiar Operative"], .pick ["mode 0"], .pick ["Tal Shiar Operative"], .wait .main2]
    (fun r => [yard r "Serra Angel" == 1, yard r "Tal Shiar Operative" == 1]) [.block [("Serra Angel", "Tal Shiar Operative")]],
  p "Tal Shiar Operative, surveil" { field := ["Tal Shiar Operative"], library := ["Opt"] } [.attack ["Tal Shiar Operative"], .pick ["mode 1"], .pick ["Opt"], .wait .main2]
    fun r => [yard r "Opt" == 1, r.life 1 == 18],
  p "Tell Me What You See, a card" { hand := ["Tell Me What You See"] } [.cast "Tell Me What You See"] (fun r => [r.handSize 0 == 1, r.life 1 == 20]) [.pick ["you draw a card"]],
  p "Tell Me What You See, four lights" { hand := ["Tell Me What You See", "Command Decision"], library := ["Opt"] }
    [.cast "Tell Me What You See", .pick ["Opt"], .resolve, .cast "Command Decision", .pick ["mode 1"], .yes]
    (fun r => [r.handSize 0 == 2, r.life 1 == 16, yard r "Opt" == 1, inHand r "Tell Me What You See" == 1]) [.pick ["they lose 4 life"]],
  p "Tenacious Drone" { field := ["Tenacious Drone"], hand := ["Stab"] } [.cast "Stab", .pick ["Tenacious Drone"]] fun r => [yard r "Tenacious Drone" == 1, onField r "Borg" == 1],
  p "Test of Loyalty, exile" { hand := ["Test of Loyalty"], theirYard := ["Opt"] } [.cast "Test of Loyalty", .pick ["mode 0"], .pick ["Opt"]] fun r => [exiled r "Opt" == 1, r.handSize 0 == 1],
  p "Test of Loyalty, return" { hand := ["Test of Loyalty"], yard := ["Opt", "Bear Cub"] } [.cast "Test of Loyalty", .pick ["mode 1"], .pick ["Bear Cub"]]
    fun r => [inHand r "Bear Cub" == 1, yard r "Opt" == 1],
  p "U.S.S. Reliant, From Hell's Heart" { hand := ["U.S.S. Reliant, From Hell's Heart"], yard := ["Bear Cub", "Darksteel Colossus"] } [.cast "U.S.S. Reliant, From Hell's Heart", .pick ["Bear Cub"]]
    fun r => [r.counters "Bear Cub" .finality == 1],
  p "U.S.S. Reliant attacks" { field := ["U.S.S. Reliant, From Hell's Heart"], yard := ["Bear Cub"] } [.attack ["U.S.S. Reliant, From Hell's Heart"], .wait .main2]
    (fun r => [r.life 1 == 16, r.counters "Bear Cub" .finality == 1, r.has "U.S.S. Reliant, From Hell's Heart" .flying]) (fix := charged "U.S.S. Reliant, From Hell's Heart" 10),
  p "Vengeance Mission" { field := ["Vengeance Mission", "Bear Cub"], hand := ["Stab"] } [.cast "Stab", .pick ["Bear Cub"]]
    fun r => [r.life 1 == 19, r.counters "Vengeance Mission" quest == 1],
  p "Vengeance Mission, the seventh counter" { field := ["Vengeance Mission"], hand := ["Stab"], theirs := ["Bear Cub"] } [.cast "Stab", .pick ["Bear Cub"]]
    (fun r => [r.life 1 == 18, r.counters "Vengeance Mission" quest == 7]) (fix := withCounters "Vengeance Mission" quest 6) ]

def black : List Test := first ++ second ++ third

end MTG.Test.TRK
