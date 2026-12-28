import MTG.Test.TRK.Helpers

/-! # Scenarios for Star Trek: blue cards -/

namespace MTG.Test.TRK
open MTG.Cards

private def first : List Test := [
  p "Anthropological Mission" { field := ["Anthropological Mission"], hand := ["Unsummon"], library := ["Stab", "Bear Cub"], theirs := ["Serra Angel"] }
    [.cast "Unsummon", .pick ["Serra Angel"]]
    fun r => [r.counters "Anthropological Mission" quest == 1, yard r "Stab" == 1, r.handSize 0 == 0],
  p "Anthropological Mission, the third counter" { field := ["Anthropological Mission"], hand := ["Unsummon", "Bear Cub"], library := ["Stab"], theirs := ["Serra Angel"] }
    [.cast "Unsummon", .pick ["Serra Angel"], .resolve, .cast "Bear Cub"]
    (fun r => [r.counters "Anthropological Mission" quest == 3, inHand r "Stab" == 1]) (fix := withCounters "Anthropological Mission" quest 2),
  p "The Caretaker" { field := ["The Caretaker"], hand := ["Command Decision"], theirLibrary := ["Forest", "Serra Angel", "Opt"] }
    [.cast "Command Decision", .pick ["mode 1"], .wait .endStep, .pick ["Serra Angel"]]
    fun r => [controls r 0 "Serra Angel" == 1, exiled r "Forest" == 1, onTop r 1 1 == ["Opt"], r.has "The Caretaker" .vigilance, r.has "The Caretaker" .ward],
  p "The Caretaker without a dilemma" { field := ["The Caretaker"], theirLibrary := ["Serra Angel"] } toEnd
    fun r => [onTop r 1 1 == ["Serra Angel"]],
  p "Cetacean Ops" { field := ["Cetacean Ops"], hand := ["Opt", "Bear Cub"] } [.cast "Opt", .resolve, .cast "Bear Cub"]
    fun r => [r.pt "Cetacean Ops" == some (4, 4), r.has "Cetacean Ops" .ward],
  p "Cloak and Phaser" { hand := ["Cloak and Phaser"], library := ["Opt", "Stab"] } [.cast "Cloak and Phaser", .pick ["Opt"]]
    fun r => [pts r "Romulan" == [(some 2, some 2), (some 2, some 2)], inHand r "Stab" == 1, yard r "Opt" == 1, tappedLands r == 4],
  p "Cloistered Telepath" { hand := ["Cloistered Telepath"], library := ["Opt"] } (theirMain ++ [.cast "Cloistered Telepath"])
    fun r => [onField r "Cloistered Telepath" == 1, yard r "Opt" == 1, r.game.turn == 6],
  p "Consider the Prime Directive, not paid" { hand := ["Consider the Prime Directive"], theirHand := ["Hero's Downfall"], field := ["Bear Cub"] }
    (theirMain ++ [.cast "Consider the Prime Directive", .pick ["mode 0"], .pick ["Hero's Downfall"]])
    (fun r => [onField r "Bear Cub" == 1, yard r "Hero's Downfall" == 1]) [.wait .main1 true, .cast "Hero's Downfall", .pick ["Bear Cub"], .no],
  p "Consider the Prime Directive, paid" { hand := ["Consider the Prime Directive"], theirHand := ["Hero's Downfall"], field := ["Bear Cub"] }
    (theirMain ++ [.cast "Consider the Prime Directive", .pick ["mode 0"], .pick ["Hero's Downfall"]])
    (fun r => [yard r "Bear Cub" == 1, tappedLands r 1 == 6]) [.wait .main1 true, .cast "Hero's Downfall", .pick ["Bear Cub"], .yes],
  p "Consider the Prime Directive, stun" { hand := ["Consider the Prime Directive"], theirs := ["Serra Angel"] }
    [.cast "Consider the Prime Directive", .pick ["mode 1"], .pick ["Serra Angel"]]
    fun r => [r.tapped "Serra Angel", r.counters "Serra Angel" .stun == 1, r.handSize 0 == 1],
  p "Consider the Prime Directive, only a card" { hand := ["Consider the Prime Directive"], theirs := ["Serra Angel"] }
    [.cast "Consider the Prime Directive", .pick ["mode 1"], .pick []] fun r => [!r.tapped "Serra Angel", r.handSize 0 == 1],
  p "Data, New Life" { field := ["Data, New Life"], hand := ["Opt"], theirHand := ["Opt"] } [.cast "Opt"] (fun r => [r.pt "Data, New Life" == some (1, 2)])
    [.wait .main1, .cast "Opt"],
  p "Deep Space Scan" { hand := ["Deep Space Scan", "Opt", "Opt", "Opt", "Opt"] } [.cast "Deep Space Scan", .wait .upkeep] fun r => [r.handSize 0 == 9, r.game.turn == 6],
  p "Deep Space Scan wears off" { hand := ["Deep Space Scan", "Opt", "Opt", "Opt", "Opt"] } ([.cast "Deep Space Scan"] ++ nextUpkeep ++ [.wait .endStep, .wait .upkeep])
    fun r => [r.handSize 0 == 7, r.game.turn == 8],
  p "Dominion Saboteur" { field := ["Captain Benjamin Sisko"], hand := ["Dominion Saboteur"] } [.cast "Dominion Saboteur", .pick ["Captain Benjamin Sisko"]]
    (fun r => [pts r "Captain Benjamin Sisko" == [(some 4, some 4), (some 4, some 4)], onField r "Dominion Saboteur" == 0])
    (fix := withCounters "Captain Benjamin Sisko" .p1p1 2),
  p "Dominion Saboteur as a Spacecraft" { hand := ["Dominion Saboteur"], theirs := ["U.S.S. Reliant, From Hell's Heart"] }
    [.cast "Dominion Saboteur", .pick ["U.S.S. Reliant, From Hell's Heart"]]
    (fun r => [controls r 0 "U.S.S. Reliant, From Hell's Heart" == 1, pts r "U.S.S. Reliant, From Hell's Heart" == [(some 4, some 3), (some 4, some 3)]])
    (fix := charged "U.S.S. Reliant, From Hell's Heart" 11),
  p "Dominion Saboteur as itself" { field := ["Bear Cub"], hand := ["Dominion Saboteur"] } [.cast "Dominion Saboteur", .pick []]
    fun r => [r.pt "Dominion Saboteur" == some (3, 3)],
  p "Emergency Holographic Crew returns" { hand := ["Emergency Holographic Crew"], yard := ["Oberth-Class Starship", "Goldvein Pick"] }
    [.cast "Emergency Holographic Crew", .pick ["mode 0"], .pick ["Oberth-Class Starship"]] fun r => [inHand r "Oberth-Class Starship" == 1, r.handSize 0 == 1],
  p "Emergency Holographic Crew surveils" { hand := ["Emergency Holographic Crew"], library := ["Opt", "Stab"] }
    [.cast "Emergency Holographic Crew", .pick ["mode 1"], .pick ["Opt", "Stab"]] fun r => [yard r "Opt" == 1, yard r "Stab" == 1],
  p "Energize" { hand := ["Energize"], theirs := ["Serra Angel"] } [.cast "Energize", .pick ["Serra Angel"]]
    fun r => [inHand r "Serra Angel" 1 == 1, yard r "Energize" == 1, tappedLands r == 2],
  p "Energize, beam me up" { field := ["Bear Cub"], yard := ["Energize"], theirs := ["Serra Angel"] } [.cast "Energize", .pick ["Serra Angel"], .pick ["Bear Cub"]]
    fun r => [inHand r "Serra Angel" 1 == 1, inHand r "Bear Cub" == 1, exiled r "Energize" == 1, tappedLands r == 4],
  p "Ensign Pavel Chekov" { hand := ["Ensign Pavel Chekov"], theirLibrary := ["Opt", "Forest", "Bear Cub", "Bajor", "Stab", "Island"] }
    [.cast "Ensign Pavel Chekov", .pick ["Bajor"], .resolve, .play "Bajor"]
    fun r => [controls r 0 "Bajor" == 1, r.life 0 == 21, exiled r "Forest" == 1, exiled r "Stab" == 1, exiled r "Island" == 0],
  cant <| p "Ensign Pavel Chekov and the other cards" { hand := ["Ensign Pavel Chekov"], theirLibrary := ["Bear Cub", "Forest", "Bajor"] }
    [.cast "Ensign Pavel Chekov", .pick ["Bajor"], .resolve, .play "Forest"] fun r => [exiled r "Forest" == 1, exiled r "Bajor" == 1],
  p "Enterprise NX-01" { field := ["Fire Elemental", "Bear Cub"], hand := ["Enterprise NX-01"], theirs := ["Serra Angel"] }
    [.cast "Enterprise NX-01", .pick ["Serra Angel"], .resolve, .use "Enterprise NX-01", .pick ["Fire Elemental"], .resolve, .use "Enterprise NX-01", .pick ["Bear Cub"]]
    fun r => [r.counters "Serra Angel" .stun == 1, r.tapped "Serra Angel", r.pt "Enterprise NX-01" == some (4, 3), r.has "Enterprise NX-01" .flying, r.has "Enterprise NX-01" .vigilance],
  p "Federation Probe pumps" { field := ["Bear Cub"], hand := ["Federation Probe"] } [.cast "Federation Probe", .pick ["mode 0"], .pick ["Bear Cub"]]
    fun r => [r.pt "Bear Cub" == some (3, 3), r.has "Federation Probe" .flying],
  p "Federation Probe surveils" { hand := ["Federation Probe"], library := ["Opt"] } [.cast "Federation Probe", .pick ["mode 1"], .pick ["Opt"]] fun r => [yard r "Opt" == 1],
  p "Guidance Failure" { hand := ["Guidance Failure"], theirs := ["Bear Cub"], theirLibrary := ["Opt"] }
    (attacked ++ [.cast "Guidance Failure", .pick ["Bear Cub"], .wait .main2])
    (fun r => [onTop r 1 1 == ["Bear Cub"], tappedLands r == 3, r.life 0 == 20]) (theirAttack ["Bear Cub"] ++ [.pick ["top"]]),
  p "Guidance Failure and a Spacecraft" { hand := ["Guidance Failure"], theirs := ["Oberth-Class Starship"], theirLibrary := ["Opt"] }
    [.cast "Guidance Failure", .pick ["Oberth-Class Starship"]]
    (fun r => [onTop r 1 1 == ["Opt"], inLibrary r "Oberth-Class Starship" == 1, tappedLands r == 4]) [.pick ["bottom"]] ]

private def second : List Test := [
  p "Gwyndala, the Progeny" { field := ["Type-2 Phaser"], hand := ["Gwyndala, the Progeny"] }
    [.cast "Gwyndala, the Progeny", .resolve, .use "Gwyndala, the Progeny", .pick ["Type-2 Phaser"]]
    fun r => [onField r "Neuroflux Heirloom" == 0, onField r "Type-2 Phaser" == 2, r.pt "Gwyndala, the Progeny" == some (4, 1)],
  p "Gwyndala's token" { field := ["Type-2 Phaser", "Bear Cub"], hand := ["Gwyndala, the Progeny"] }
    [.cast "Gwyndala, the Progeny", .resolve, .use "Gwyndala, the Progeny", .pick ["Type-2 Phaser"], .wait .endStep, .wait .upkeep, .wait .main1 true,
      .use "Neuroflux Heirloom", .pick ["Bear Cub"]]
    fun r => [onField r "Neuroflux Heirloom" == 1, r.pt "Gwyndala, the Progeny" == some (1, 1), r.pt "Bear Cub" == some (3, 3), tappedLands r == 2],
  p "Highly Illogical" { hand := ["Highly Illogical"], field := ["Bear Cub"], theirHand := ["Stab"] }
    (theirMain ++ [.cast "Highly Illogical", .no, .pick ["Stab"]]) (fun r => [onField r "Bear Cub" == 1, tappedLands r == 2]) [.wait .main1 true, .cast "Stab", .pick ["Bear Cub"]],
  p "Highly Illogical with kicker" { hand := ["Highly Illogical"], field := ["Bear Cub"], theirHand := ["Hero's Downfall"] }
    (theirMain ++ [.cast "Highly Illogical", .yes, .pick ["Hero's Downfall"]])
    (fun r => [onField r "Bear Cub" == 1, tappedLands r == 4]) [.wait .main1 true, .cast "Hero's Downfall", .pick ["Bear Cub"]],
  p "Highly Illogical without enough mana for kicker" { hand := ["Highly Illogical"], field := ["Bear Cub", "Island", "Island", "Island"], theirHand := ["Hero's Downfall"], noLands := true, theirs := only ["Swamp"] 3 }
    (theirMain ++ [.cast "Highly Illogical"]) (fun r => [yard r "Bear Cub" == 1, inHand r "Highly Illogical" == 1]) [.wait .main1 true, .cast "Hero's Downfall", .pick ["Bear Cub"]],
  p "H.M.S. Bounty, Unlikely Timeship" { hand := ["H.M.S. Bounty, Unlikely Timeship"], library := ["Opt", "Humpback Whales"] }
    [.cast "H.M.S. Bounty, Unlikely Timeship", .yes, .pick ["Humpback Whales"]] fun r => [inHand r "Humpback Whales" == 1],
  p "H.M.S. Bounty travels in time" { field := ["H.M.S. Bounty, Unlikely Timeship", "Humpback Whales"] }
    [.attack ["H.M.S. Bounty, Unlikely Timeship"], .wait .main2, .wait .endStep, .wait .main1]
    (fun r => [r.life 1 == 17, r.handSize 0 == 2, r.game.turn == 6, r.game.active == 0]) (fix := charged "H.M.S. Bounty, Unlikely Timeship" 8),
  p "H.M.S. Bounty travels only once" { field := ["H.M.S. Bounty, Unlikely Timeship", "Humpback Whales"] }
    [.attack ["H.M.S. Bounty, Unlikely Timeship"], .wait .main2, .attack ["H.M.S. Bounty, Unlikely Timeship"], .wait .main2, .wait .endStep, .wait .upkeep]
    (fun r => [r.life 1 == 14, r.handSize 0 == 3, r.game.turn == 7, r.game.active == 1]) (fix := charged "H.M.S. Bounty, Unlikely Timeship" 8),
  p "H.M.S. Bounty without a Whale" { field := ["H.M.S. Bounty, Unlikely Timeship"] }
    [.attack ["H.M.S. Bounty, Unlikely Timeship"], .wait .main2, .wait .endStep, .wait .upkeep]
    (fun r => [r.life 1 == 17, r.handSize 0 == 1, r.game.active == 1]) (fix := charged "H.M.S. Bounty, Unlikely Timeship" 8),
  p "Hoshi Sato, Exolinguist" { field := ["Bear Cub", "Vexing Drone"], hand := ["Hoshi Sato, Exolinguist"], library := ["Opt", "Stab", "Forest", "Savannah Lions"] }
    [.cast "Hoshi Sato, Exolinguist", .pick ["Forest"]] fun r => [inHand r "Forest" == 1, r.handSize 0 == 1, onTop r 1 == ["Savannah Lions"]],
  p "Humpback Whales" { hand := ["Humpback Whales"] } [.cast "Humpback Whales"]
    fun r => [r.pt "Humpback Whales" == some (5, 6), r.has "Humpback Whales" .ward, r.has "Humpback Whales" .vigilance],
  p "Humpback Whales, landcycling" { hand := ["Humpback Whales"], library := ["Opt", "Island"] } [.use "Humpback Whales", .pick ["Island"]]
    fun r => [inHand r "Island" == 1, yard r "Humpback Whales" == 1],
  p "Interstellar Effigy" { hand := ["Interstellar Effigy"], theirs := ["Serra Angel"] } [.cast "Interstellar Effigy", .pick ["Serra Angel"]] fun r => [inHand r "Serra Angel" 1 == 1],
  p "Jett Reno, Problem Solver" { field := ["Jett Reno, Problem Solver"], hand := ["Command Decision"], library := ["Forest", "Opt", "Stab"] }
    [.cast "Command Decision", .pick ["mode 1"], .resolve, .attack ["Jett Reno, Problem Solver"], .pick ["Opt"], .wait .main2]
    fun r => [r.pt "Jett Reno, Problem Solver" == some (2, 3), inHand r "Forest" == 1, yard r "Opt" == 1, r.handSize 0 == 1],
  p "Jett Reno with power 4" { field := ["Jett Reno, Problem Solver"], library := ["Opt"] } [.attack ["Jett Reno, Problem Solver"], .wait .main2]
    (fun r => [inHand r "Opt" == 1, r.life 1 == 16]) (fix := withCounters "Jett Reno, Problem Solver" .p1p1 3),
  p "Kobayashi Maru Scenario" { field := ["Kobayashi Maru Scenario"], theirs := ["Bear Cub", "Serra Angel"] }
    (nextUpkeep ++ [.pick ["mode 0"], .pick ["Bear Cub"]] ++ nextUpkeep ++ [.pick ["mode 2"]] ++ nextUpkeep ++ [.pick ["mode 1"]])
    fun r => [inHand r "Bear Cub" 1 == 1, onField r "Officer" == 2, r.handSize 0 == 4, r.game.turn == 11],
  p "Kobayashi Maru Scenario is lost" { field := ["Kobayashi Maru Scenario"] }
    (nextUpkeep ++ [.pick ["mode 0"]] ++ nextUpkeep ++ [.pick ["mode 1"]] ++ nextUpkeep ++ [.pick ["mode 2"]] ++ nextUpkeep) fun r => [r.won 1],
  p "Lieutenant Commander Data" { field := ["Lieutenant Commander Data", "Bear Cub"], hand := ["Opt"], theirHand := ["Opt"] }
    [.cast "Opt", .resolve, .use "Lieutenant Commander Data", .pick ["Lieutenant Commander Data"], .pick ["Bear Cub"], .pick ["Bear Cub"]]
    (fun r => [r.pt "Lieutenant Commander Data" == some (3, 3), r.counters "Bear Cub" .p1p1 == 0, r.handSize 0 == 2])
    [.wait .main1, .cast "Opt"] (withCounters "Bear Cub" .p1p1 2),
  p "Lt. Cmdr. Geordi La Forge" { field := ["Lt. Cmdr. Geordi La Forge", "Warp Core", "Oberth-Class Starship"], hand := ["Pure Energy"] }
    [.use "Warp Core", .pick ["Oberth-Class Starship"], .resolve, .use "Oberth-Class Starship", .pick ["Lt. Cmdr. Geordi La Forge"], .resolve, .cast "Pure Energy", .pick ["Lt. Cmdr. Geordi La Forge"]]
    fun r => [r.counters "Oberth-Class Starship" charge == 10, r.pt "Lt. Cmdr. Geordi La Forge" == some (5, 4)],
  p "Lt. Cmdr. Geordi La Forge and somebody else's counters" { field := ["Lt. Cmdr. Geordi La Forge"], theirs := ["Warp Core", "Oberth-Class Starship"] }
    [.wait .endStep, .wait .upkeep, .wait .main2] (fun r => [r.counters "Oberth-Class Starship" charge == 2]) [.wait .main1 true, .use "Warp Core", .pick ["Oberth-Class Starship"]],
  p "Make It So untaps" { field := ["Goldvein Pick"], hand := ["Make It So"] } [.cast "Make It So", .pick ["mode 0"], .pick ["Goldvein Pick"], .pick ["player 1"]]
    (fun r => [!r.tapped "Goldvein Pick", r.handSize 1 == 2, r.handSize 0 == 0]) (fix := tappedAtFirst "Goldvein Pick"),
  p "Make It So creates" { hand := ["Make It So"] } [.cast "Make It So", .pick ["mode 1"]] fun r => [onField r "Officer" == 1, r.handSize 0 == 2],
  p "Marooned" { hand := ["Marooned"], theirs := ["Serra Angel"] } [.cast "Marooned", .pick ["Serra Angel"], .yes, .wait .endStep, .wait .draw]
    fun r => [r.tapped "Serra Angel", tappedLands r == 4, r.game.turn == 6],
  p "Marooned without paying" { hand := ["Marooned"], theirs := ["Goldvein Pick"] } [.cast "Marooned", .pick ["Goldvein Pick"], .no] fun r => [!r.tapped "Goldvein Pick", tappedLands r == 1],
  p "Marooned stops beaming up" { field := ["Bear Cub"], hand := ["Marooned"], yard := ["Open Communications"] }
    [.cast "Marooned", .pick ["Bear Cub"], .no, .resolve, .cast "Open Communications"] fun r => [onField r "Bear Cub" == 1, yard r "Open Communications" == 1],
  p "Marooned and another creature" { field := ["Bear Cub", "Savannah Lions"], hand := ["Marooned"], yard := ["Open Communications"] }
    [.cast "Marooned", .pick ["Bear Cub"], .no, .resolve, .cast "Open Communications"]
    fun r => [onField r "Bear Cub" == 1, inHand r "Savannah Lions" == 1, exiled r "Open Communications" == 1],
  p "Melkotian Adjudicator" { field := ["Melkotian Adjudicator"], hand := ["Command Decision"] } [.cast "Command Decision", .pick ["mode 1"]]
    fun r => [r.pt "Melkotian Adjudicator" == some (3, 2), r.has "Melkotian Adjudicator" .flying, r.has "Melkotian Adjudicator" .vigilance],
  p "Mr. Spock, Science Officer" { field := ["Mr. Spock, Science Officer"], hand := ["Opt"], theirHand := ["Opt"] }
    [.cast "Opt", .resolve, .wait .endStep, .wait .main1 true] (fun r => [r.handSize 0 == 4, r.handSize 1 == 2]) [.wait .main1, .cast "Opt"],
  p "Nyota Uhura, Communications" { hand := ["Nyota Uhura, Communications", "Opt"], theirHand := ["Opt", "Hero's Downfall"], field := ["Bear Cub"] }
    [.cast "Nyota Uhura, Communications", .num 1, .resolve, .cast "Opt", .wait .main2]
    (fun r => [r.handSize 0 == 2, yard r "Bear Cub" == 1]) [.once "Nyota Uhura, Communications", .cast "Opt", .cast "Hero's Downfall", .pick ["Bear Cub"]],
  p "Open Communications" { hand := ["Open Communications"] } [.cast "Open Communications"] fun r => [r.handSize 0 == 1, tappedLands r == 1],
  p "Open Communications, beam me up" { field := ["Bear Cub"], yard := ["Open Communications"] } [.cast "Open Communications", .pick ["Bear Cub"]]
    fun r => [r.handSize 0 == 2, inHand r "Bear Cub" == 1, tappedLands r == 3, exiled r "Open Communications" == 1] ]

private def third : List Test := [
  p "Romulan Bird-of-Prey" { field := ["Romulan Bird-of-Prey"], hand := ["Opt", "Bear Cub"] } [.cast "Opt", .resolve, .cast "Bear Cub"]
    fun r => [r.counters "Romulan Bird-of-Prey" charge == 2, r.has "Romulan Bird-of-Prey" .hexproof],
  p "Romulan Bird-of-Prey is a creature" { field := ["Romulan Bird-of-Prey"], hand := ["Opt"] } [.cast "Opt"]
    (fun r => [r.counters "Romulan Bird-of-Prey" charge == 8, !r.has "Romulan Bird-of-Prey" .hexproof, r.has "Romulan Bird-of-Prey" .flying,
      r.pt "Romulan Bird-of-Prey" == some (4, 4)]) (fix := charged "Romulan Bird-of-Prey" 8),
  p "Rules of Acquisition, take" { hand := ["Rules of Acquisition"], theirs := ["Serra Angel"] } [.cast "Rules of Acquisition", .pick ["mode 0"], .pick ["Serra Angel"]]
    fun r => [controls r 0 "Serra Angel" == 1, r.handSize 1 == 3, r.handSize 0 == 0],
  p "Rules of Acquisition, give" { field := ["Bear Cub"], hand := ["Rules of Acquisition"] }
    [.cast "Rules of Acquisition", .pick ["mode 1"], .pick ["player 1"], .pick ["Bear Cub"]] fun r => [controls r 1 "Bear Cub" == 1, r.handSize 0 == 3, r.handSize 1 == 0],
  -- BUG Scotty, Miracle Worker
  -- p "Scotty, Miracle Worker" { field := ["Scotty, Miracle Worker", "Bear Cub"], yard := ["Opt", "Stab"] } [.cast "Opt"]
  --   fun r => [inHand r "Bear Cub" == 1, onField r "Scotty, Miracle Worker" == 1, exiled r "Opt" == 1, yard r "Stab" == 1, r.handSize 0 == 2, tappedLands r == 1],
  -- BUG Scotty can't beam up alone
  -- p "Scotty can't beam up alone" { field := ["Scotty, Miracle Worker"], yard := ["Opt"] } [.cast "Opt"]
  --   fun r => [onField r "Scotty, Miracle Worker" == 1, yard r "Opt" == 1],
  -- BUG Scotty is chosen, but somebody else goes
  -- p "Scotty is chosen, but somebody else goes" { field := ["Scotty, Miracle Worker", "Bear Cub", "Savannah Lions"], yard := ["Opt"] }
  --   [.cast "Opt", .pick ["Scotty, Miracle Worker", "Savannah Lions"]] fun r => [onField r "Scotty, Miracle Worker" == 1, inHand r "Savannah Lions" == 1],
  p "Scotty and Marooned" { field := ["Scotty, Miracle Worker", "Bear Cub", "Savannah Lions"], hand := ["Marooned"], yard := ["Opt"] }
    [.cast "Marooned", .pick ["Bear Cub"], .no, .resolve, .cast "Opt", .pick ["Bear Cub", "Savannah Lions"]]
    fun r => [onField r "Bear Cub" == 1, inHand r "Savannah Lions" == 1],
  -- BUG Scotty and a marooned creature
  -- p "Scotty and a marooned creature" { field := ["Scotty, Miracle Worker", "Bear Cub"], hand := ["Marooned"], yard := ["Opt"] }
  --   [.cast "Marooned", .pick ["Bear Cub"], .no, .resolve, .cast "Opt"] fun r => [onField r "Bear Cub" == 1, yard r "Opt" == 1],
  p "Scotty in combat" { field := ["Scotty, Miracle Worker", "Bear Cub"], yard := ["Opt"] }
    [.wait .beginCombat, .cast "Opt"] fun r => [exiled r "Opt" == 1, r.game.step == .main2, r.game.turn == 5],
  p "Scotty on the other player's turn" { field := ["Scotty, Miracle Worker", "Bear Cub"], yard := ["Opt"] }
    (theirMain ++ [.cast "Opt"]) fun r => [exiled r "Opt" == 1, r.game.turn == 7],
  p "Scotty doesn't help with creatures" { field := ["Scotty, Miracle Worker", "Bear Cub"], yard := ["Savannah Lions", "Test of Conviction"] }
    [.cast "Test of Conviction", .pick ["mode 1"]] fun r => [yard r "Savannah Lions" == 1, exiled r "Test of Conviction" == 1, r.handSize 0 == 3, tappedLands r == 2],
  p "Seven of Nine, Unassimilated" { field := ["Seven of Nine, Unassimilated"] } nextMain fun r => [r.handSize 0 == 2],
  p "Seven of Nine in a small world" { field := "Seven of Nine, Unassimilated" :: only ["Plains", "Island", "Swamp", "Forest"] 1, noLands := true }
    nextMain fun r => [r.handSize 0 == 1, r.game.turn == 7],
  p "Seven of Nine grows" { field := ["Seven of Nine, Unassimilated", "Bajor", "Vulcan"] } [.use "Seven of Nine, Unassimilated"] fun r => [r.pt "Seven of Nine, Unassimilated" == some (7, 9)],
  cant <| p "Seven of Nine with six worlds" { field := ["Seven of Nine, Unassimilated", "Bajor"] } [.use "Seven of Nine, Unassimilated"]
    fun r => [r.pt "Seven of Nine, Unassimilated" == some (0, 4)],
  p "Starfleet Spanner Jockey" { field := ["Starfleet Spanner Jockey"], hand := ["Opt"] } [.cast "Opt", .resolve, .attack ["Starfleet Spanner Jockey"], .wait .main2]
    fun r => [r.life 1 == 17, r.has "Starfleet Spanner Jockey" .defender],
  p "Starfleet Spanner Jockey stays home" { field := ["Starfleet Spanner Jockey", "Bear Cub"], hand := ["Savannah Lions"] }
    [.cast "Savannah Lions", .resolve, .attack ["Starfleet Spanner Jockey", "Bear Cub"], .wait .main2] fun r => [r.life 1 == 18, !r.tapped "Starfleet Spanner Jockey"],
  p "Subcommander T'Pol counters" { hand := ["Subcommander T'Pol"], theirs := ["Timid Shieldbearer"] }
    (theirMain ++ [.cast "Subcommander T'Pol", .pick ["mode 0"]]) (fun r => [r.pt "Timid Shieldbearer" == some (2, 2)]) [.wait .main1 true, .use "Timid Shieldbearer"],
  p "Subcommander T'Pol stuns" { hand := ["Subcommander T'Pol"], theirs := ["Diamond Mare"] } [.cast "Subcommander T'Pol", .pick ["mode 1"], .pick ["Diamond Mare"]]
    fun r => [r.tapped "Diamond Mare", r.counters "Diamond Mare" .stun == 1],
  p "Suurok-Class Science Vessel" { field := ["Fire Elemental"], hand := ["Suurok-Class Science Vessel"] }
    [.cast "Suurok-Class Science Vessel", .resolve, .use "Suurok-Class Science Vessel"]
    fun r => [r.handSize 0 == 1, r.pt "Suurok-Class Science Vessel" == some (3, 2), r.has "Suurok-Class Science Vessel" .flying],
  p "Suus Mahna Practitioner" { field := ["Suus Mahna Practitioner"], theirs := ["Serra Angel"] } [.use "Suus Mahna Practitioner", .pick ["Serra Angel"]]
    fun r => [r.tapped "Serra Angel", tappedLands r == 1],
  p "Suus Mahna Practitioner with one land name" { field := "Suus Mahna Practitioner" :: only ["Island"] 5, theirs := ["Serra Angel"], noLands := true }
    [.use "Suus Mahna Practitioner", .pick ["Serra Angel"]] fun r => [r.tapped "Serra Angel", tappedLands r == 4],
  p "Test of Priorities draws" { hand := ["Test of Priorities"], library := ["Opt", "Stab", "Forest"] } [.cast "Test of Priorities", .pick ["mode 0"], .pick ["Opt", "Stab"]]
    fun r => [yard r "Opt" == 1, yard r "Stab" == 1, inHand r "Forest" == 1],
  p "Test of Priorities hides a creature" { field := ["Bear Cub"], hand := ["Test of Priorities"] } [.cast "Test of Priorities", .pick ["mode 1"], .pick ["Bear Cub"]]
    fun r => [exiled r "Bear Cub" == 1],
  p "Test of Priorities brings it back" { field := ["Bear Cub"], hand := ["Test of Priorities"] } [.cast "Test of Priorities", .pick ["mode 1"], .pick ["Bear Cub"], .wait .endStep]
    fun r => [onField r "Bear Cub" == 1],
  p "Those Old Scientists" { hand := ["Those Old Scientists"], library := ["Opt", "Bear Cub", "Forest"] }
    ([.cast "Those Old Scientists", .pick ["Opt", "Bear Cub"]] ++ nextMain ++ [.pick ["Opt"]] ++ nextMain ++ [.pick ["Bear Cub", "Those Old Scientists"]])
    fun r => [inHand r "Opt" == 1, inLibrary r "Bear Cub" == 1, r.handSize 0 == 3],
  p "V'Ger, the Intruder enters" { hand := ["V'Ger, the Intruder"], theirHand := ["Opt"] } [.cast "V'Ger, the Intruder", .pick ["mode 0"]]
    fun r => [r.handSize 0 == 1, r.has "V'Ger, the Intruder" .flying],
  p "V'Ger, the Intruder attacks" { field := ["V'Ger, the Intruder", "Bear Cub"], theirs := ["Serra Angel"] }
    [.attack ["V'Ger, the Intruder"], .pick ["mode 1"], .wait .endStep, .wait .upkeep]
    fun r => [r.life 1 == 15, r.pt "Serra Angel" == some (3, 4), r.pt "Bear Cub" == some (2, 2), r.game.turn == 6],
  p "V'Ger's effect ends" { field := ["V'Ger, the Intruder"], theirs := ["Serra Angel"] } ([.attack ["V'Ger, the Intruder"], .pick ["mode 1"]] ++ nextUpkeep)
    fun r => [r.pt "Serra Angel" == some (4, 4)],
  p "Vulcan Mind-Meld" { field := only ["Island"] 6, hand := ["Vulcan Mind-Meld"], library := ["Bajor", "Opt"], theirLibrary := ["Savannah Lions", "Forest", "Stab"], noLands := true }
    [.cast "Vulcan Mind-Meld", .resolve, .cast "Savannah Lions", .resolve, .play "Forest"]
    fun r => [controls r 0 "Savannah Lions" == 1, controls r 0 "Forest" == 1, r.game.exile.length == 1, onTop r 1 == ["Opt"], onTop r 1 1 == ["Stab"]],
  p "Vulcan Mind-Meld, the other player's card" { hand := ["Vulcan Mind-Meld"], library := ["Bajor"], theirLibrary := ["Opt", "Opt"] }
    [.cast "Vulcan Mind-Meld", .wait .endStep, .wait .upkeep, .wait .main2] (fun r => [controls r 1 "Bajor" == 1, r.life 1 == 21]) [.wait .main1 true, .play "Bajor"],
  p "Wesley Crusher bounces and pushes" { field := ["Bear Cub"], hand := ["Wesley Crusher, Starfleet Cadet"], theirs := ["Savannah Lions", "Serra Angel"] }
    [.cast "Wesley Crusher, Starfleet Cadet", .pick ["mode 1", "mode 2"], .pick ["Savannah Lions"], .pick ["Bear Cub"], .resolve, .attack ["Bear Cub"], .wait .main2]
    fun r => [inHand r "Savannah Lions" 1 == 1, r.life 1 == 18, !canBlock r "Serra Angel" "Bear Cub"],
  p "Wesley Crusher counters and draws" { field := ["Bear Cub"], hand := ["Wesley Crusher, Starfleet Cadet"], library := ["Opt", "Stab"], theirHand := ["Hero's Downfall"] }
    (theirMain ++ [.cast "Wesley Crusher, Starfleet Cadet", .pick ["mode 0", "mode 3"], .pick ["Hero's Downfall"], .pick ["player 0"]])
    (fun r => [onField r "Bear Cub" == 1, yard r "Opt" == 1, yard r "Stab" == 1, r.handSize 0 == 0]) [.wait .main1 true, .cast "Hero's Downfall", .pick ["Bear Cub"], .no],
  p "Zefram Cochrane, Warp Pioneer" { field := ["Zefram Cochrane, Warp Pioneer"], library := ["Oberth-Class Starship", "Plains", "Opt"] }
    [.cast "Oberth-Class Starship", .pick ["Plains"]] fun r => [r.counters "Oberth-Class Starship" charge == 2, inHand r "Plains" == 1],
  p "Zefram Cochrane, one each turn" { field := ["Zefram Cochrane, Warp Pioneer"], library := ["Goldvein Pick", "Goldvein Pick", "Goldvein Pick"] }
    [.cast "Goldvein Pick", .resolve] fun r => [onField r "Goldvein Pick" == 1, (r.seenBy 0 .library 0).head? == some "Goldvein Pick",
      (r.seenBy 1 .library 0).head? != some "Goldvein Pick"],
  p "Zefram Cochrane waits" { field := ["Zefram Cochrane, Warp Pioneer"], library := ["Goldvein Pick", "Goldvein Pick", "Goldvein Pick"] }
    [.cast "Goldvein Pick", .resolve, .cast "Goldvein Pick"] fun r => [onField r "Goldvein Pick" == 2, r.game.turn == 7],
  p "Zefram Cochrane and a creature card" { field := ["Zefram Cochrane, Warp Pioneer"], library := ["Bear Cub"] } [.cast "Bear Cub"]
    -- drawn first
    fun r => [onField r "Bear Cub" == 1, r.game.turn == 7] ]

def blue : List Test := first ++ second ++ third

end MTG.Test.TRK
