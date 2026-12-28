import MTG.Test.TMT.Green

/-! # Scenarios for Teenage Mutant Ninja Turtles: gold and hybrid cards -/

namespace MTG.Test.TMT
open MTG.Cards

private def gold1 : List Test := [
  p "Baxter Stockman" { hand := ["Baxter Stockman"] } [.cast "Baxter Stockman", .pick ["Robot"], .wait .main2]
    fun r => [r.pt "Robot" == some (4, 1), r.has "Robot" .firstStrike, r.has "Robot" .vigilance],
  p "Bebop & Rocksteady" { field := ["Bebop & Rocksteady"], hand := ["Stab", "Opt"] } [.attack ["Bebop & Rocksteady"], .yes, .pick ["Opt"], .wait .main2]
    fun r => [r.life 1 == 13, yard r "Opt" == 1, inHand r "Stab" == 1, landCount r == 15],
  p "Bebop & Rocksteady sacrifice something" { field := ["Bebop & Rocksteady"], hand := ["Stab"] } [.attack ["Bebop & Rocksteady"], .no, .pick ["Island"], .wait .main2]
    fun r => [r.life 1 == 13, inHand r "Stab" == 1, landCount r == 14, yard r "Island" == 1],
  p "Bebop & Rocksteady block" { field := ["Bebop & Rocksteady"], theirs := ["Bear Cub"] }
    [.block [("Bebop & Rocksteady", "Bear Cub")], .pick ["Bebop & Rocksteady"], .wait .endCombat]
    (fun r => [yard r "Bebop & Rocksteady" == 1, r.life 0 == 20, onField r "Bear Cub" == 1]) [.attack ["Bear Cub"]],
  p "Brilliance Unleashed" { hand := ["Brilliance Unleashed"], yard := ["Goldvein Pick"], theirs := ["Serra Angel"] }
    [.cast "Brilliance Unleashed", .pick ["mode 0", "mode 1"], .pick ["Serra Angel"], .pick ["Goldvein Pick"]]
    fun r => [yard r "Serra Angel" == 1, r.pt "Goldvein Pick" == some (3, 3), r.has "Goldvein Pick" .flying, hasType r "Goldvein Pick" .robot, isA r "Goldvein Pick" .artifact],
  p "Brilliance Unleashed on a creature card" { hand := ["Brilliance Unleashed"], yard := ["Gleaming Barrier"] }
    [.cast "Brilliance Unleashed", .pick ["mode 1"], .pick ["Gleaming Barrier"]]
    fun r => [r.pt "Gleaming Barrier" == some (0, 4), !r.has "Gleaming Barrier" .flying, !hasType r "Gleaming Barrier" .robot],
  p "Brilliance Unleashed, only damage" { hand := ["Brilliance Unleashed"], yard := ["Goldvein Pick"], theirs := ["Serra Angel"] }
    [.cast "Brilliance Unleashed", .pick ["mode 0"], .pick ["Serra Angel"]] fun r => [yard r "Serra Angel" == 1, yard r "Goldvein Pick" == 1],
  p "Dark Leo & Shredder" { field := ["Dark Leo & Shredder", "Foot Elite", "Bear Cub"], theirs := ["Serra Angel"] }
    [.attack ["Dark Leo & Shredder", "Foot Elite"], .pick ["Bear Cub"], .wait .endCombat]
    (fun r => [r.life 1 == 19, yard r "Serra Angel" == 1, r.pt "Ninja" == some (1, 1), !r.has "Bear Cub" .deathtouch]) [.block [("Serra Angel", "Foot Elite")]],
  -- the new token is the fifth Ninja; 19 becomes 9
  p "Dark Leo & Shredder with five Ninjas" { field := ["Dark Leo & Shredder", "Foot Elite", "Foot Elite", "Foot Ninjas"] }
    [.attack ["Dark Leo & Shredder"], .wait .endCombat] fun r => [r.life 1 == 9, !r.has "Foot Elite" .deathtouch],
  p "Dark Leo & Shredder with four Ninjas" { field := ["Dark Leo & Shredder", "Foot Elite", "Foot Elite"], theirs := ["Foot Ninjas"] }
    [.attack ["Dark Leo & Shredder"], .wait .endCombat] fun r => [r.life 1 == 19],
  p "Dark Leo & Shredder, sneaking" { field := ["Bear Cub"], hand := ["Dark Leo & Shredder"] } (sneakIn "Dark Leo & Shredder" ++ [.wait .endCombat])
    fun r => [r.life 1 == 19, onField r "Ninja" == 1, tappedLands r == 2],
  p "Don & Leo, Problem Solvers" { field := ["Don & Leo, Problem Solvers", "Mouser Foundry", "Crustacean Commando"], theirs := ["Bear Cub"] }
    [.pick ["Mouser Foundry"], .pick ["Crustacean Commando"], .wait .endStep]
    fun r => [onField r "Robot" == 2, onField r "Mutagen" == 1, onField r "Mouser Foundry" == 1, onField r "Crustacean Commando" == 1],
  p "Don & Leo leave everything" { field := ["Don & Leo, Problem Solvers", "Mouser Foundry", "Crustacean Commando"] } [.pick [], .pick [], .wait .endStep]
    fun r => [onField r "Robot" == 0, onField r "Mutagen" == 0, r.has "Don & Leo, Problem Solvers" .vigilance],
  p "Don & Raph, Hard Science" { field := ["Don & Raph, Hard Science", "Goldvein Pick", "Fishing Pole"], hand := ["Bear Cub", "Quick Study", "Quick Study"] }
    [.attack ["Don & Raph, Hard Science"], .wait .main2, .cast "Bear Cub", .resolve, .cast "Quick Study", .resolve, .cast "Quick Study"]
    fun r => [tappedLands r == 6, r.handSize 0 == 4, r.has "Don & Raph, Hard Science" .menace],
  p "Don & Raph, before the attack" { field := ["Don & Raph, Hard Science", "Goldvein Pick", "Fishing Pole"], hand := ["Quick Study"] } [.cast "Quick Study"]
    fun r => [tappedLands r == 3],
  p "EPF Point Squad" { field := ["EPF Point Squad"], hand := ["Bear Cub"], theirHand := ["Savannah Lions"] } ([.cast "Bear Cub"] ++ theirMain)
    (fun r => [r.pt "EPF Point Squad" == some (3, 2)]) [.cast "Savannah Lions"],
  p "Foot Elite" { field := ["Foot Elite", "Bear Cub"], theirs := ["Serra Angel"] } [.attack ["Foot Elite", "Bear Cub"], .pick ["Bear Cub"], .wait .main2]
    (fun r => [r.life 1 == 18, r.pt "Bear Cub" == some (3, 2), damageOn r "Bear Cub" == [4]]) [.block [("Serra Angel", "Bear Cub")]],
  p "Foot Elite, alone" { field := ["Foot Elite"], theirs := ["Bear Cub"] } [.attack ["Foot Elite"], .wait .main2]
    fun r => [r.life 1 == 18, r.pt "Foot Elite" == some (2, 4)],
  p "Foot Ninjas" { hand := ["Foot Ninjas"] } [.cast "Foot Ninjas"] fun r => [r.life 0 == 23, tappedLands r == 6],
  p "Foot Ninjas, sneaking" { field := ["Bear Cub"], hand := ["Foot Ninjas"] } (sneakIn "Foot Ninjas" ++ [.wait .endCombat])
    fun r => [r.life 0 == 23, r.life 1 == 15, tappedLands r == 4],
  p "Genghis Frog" { hand := ["Genghis Frog", "Jennika, Bad Apple Big Sister", "Bear Cub"] }
    [.cast "Genghis Frog", .resolve, .cast "Jennika, Bad Apple Big Sister", .resolve, .cast "Bear Cub"]
    fun r => [onField r "Mutagen" == 3, r.has "Genghis Frog" .trample],
  p "Genghis Frog and others' Mutants" { field := ["Genghis Frog"], theirHand := ["Slithering Cryptid"] } theirMain
    (fun r => [controls r "Mutagen" == 0, controls r "Mutagen" 1 == 1]) [.cast "Slithering Cryptid"],
  p "Go Ninja Go" { field := ["Crustacean Commando", "Serra Angel"], hand := ["Go Ninja Go"], theirs := ["Serra Angel"] }
    [.cast "Go Ninja Go", .pick ["mode 0", "mode 1"], .pick ["Crustacean Commando"], .pick ["Serra Angel"]]
    fun r => [onField r "Mutagen" == 1, controls r "Serra Angel" == 1, controls r "Serra Angel" 1 == 0, onField r "Crustacean Commando" == 1],
  p "Go Ninja Go, only damage" { field := ["Bear Cub", "Savannah Lions"], hand := ["Go Ninja Go"], theirs := ["Serra Angel"] }
    [.cast "Go Ninja Go", .pick ["mode 1"], .pick ["Serra Angel"]] fun r => [damageOn r "Serra Angel" == [2]],
  p "Ice Cream Kitty" { field := ["Ice Cream Kitty", "Bear Cub"] } [.use "Ice Cream Kitty", .pick ["Bear Cub"], .resolve, .use "Ice Cream Kitty"]
    fun r => [yard r "Bear Cub" == 1, r.handSize 0 == 1, yard r "Ice Cream Kitty" == 1, r.life 0 == 23, tappedLands r == 4],
  p "Ice Cream Kitty and a token" { field := ["Ice Cream Kitty", "Goldvein Pick"], hand := ["Party Dude"] }
    [.cast "Party Dude", .resolve, .use "Ice Cream Kitty", .pick ["Food"]] fun r => [controls r "Food" == 0, controls r "Food" 1 == 1, r.handSize 0 == 1],
  p "Karai, Future of the Foot" { field := ["Karai, Future of the Foot"], yard := ["Serra Angel", "Opt"] }
    [.attack ["Karai, Future of the Foot"], .pick ["Serra Angel"], .wait .endCombat] fun r => [r.life 1 == 17, inHand r "Serra Angel" == 1],
  p "Karai, sneaking" { field := ["Bear Cub"], hand := ["Karai, Future of the Foot"], yard := ["Serra Angel"] }
    (sneakIn "Karai, Future of the Foot" ++ [.pick ["Serra Angel"], .wait .endCombat]) fun r => [r.life 1 == 17, onField r "Serra Angel" == 1, tappedLands r == 4],
  p "Karai, a turn after sneaking" { field := ["Bear Cub"], hand := ["Karai, Future of the Foot"], yard := ["Serra Angel", "Savannah Lions"] }
    (sneakIn "Karai, Future of the Foot" ++ [.pick ["Serra Angel"], .wait .main2] ++ nextMain ++ [.attack ["Karai, Future of the Foot"], .pick ["Savannah Lions"], .wait .endCombat]) fun r => [r.life 1 == 14, onField r "Serra Angel" == 1, inHand r "Savannah Lions" == 1],
  p "Karai's Technique" { field := ["Savannah Lions"], hand := ["Karai's Technique"], theirs := ["Bear Cub"] }
    [.cast "Karai's Technique", .pick ["mode 0", "mode 1"], .pick ["Savannah Lions"], .pick ["Bear Cub"]]
    fun r => [r.pt "Savannah Lions" == some (5, 4), yard r "Bear Cub" == 1, tappedLands r == 3],
  p "Karai's Technique, sneaking" { field := ["Bear Cub", "Savannah Lions"], hand := ["Karai's Technique"], theirs := ["Serra Angel"] }
    [.attack ["Bear Cub", "Savannah Lions"], .wait .declareBlockers, .cast "Karai's Technique" 1, .pick ["mode 0"], .pick ["Savannah Lions"], .pick ["Bear Cub"], .wait .endCombat] fun r => [r.life 1 == 15, tappedLands r == 2, onField r "Serra Angel" == 1],
  p "Karai's Technique, only to shrink" { hand := ["Karai's Technique"], theirs := ["Serra Angel"] } [.cast "Karai's Technique", .pick ["mode 1"], .pick ["Serra Angel"]]
    fun r => [r.pt "Serra Angel" == some (1, 1)] ]

private def gold2 : List Test := [
  p "Krang & Shredder" { field := ["Bear Cub"], hand := ["Krang & Shredder", "Unsummon"], theirLibrary := ["Forest", "Island", "Opt", "Stab"] }
    (gone ++ [.cast "Krang & Shredder", .wait .endStep, .pick ["Opt"]])
    fun r => [exiled r "Forest" == 1, exiled r "Island" == 1, yard r "Opt" == 1, onTop r 1 1 == ["Stab"], r.handSize 0 == 2],
  p "Krang & Shredder, nobody has left" { hand := ["Krang & Shredder"], theirLibrary := ["Opt", "Stab"] } [.cast "Krang & Shredder", .wait .endStep]
    fun r => [exiled r "Opt" == 1, onTop r 1 1 == ["Stab"], r.asked.isEmpty],
  p "Krang & Shredder attack" { field := ["Krang & Shredder"], hand := ["Unsummon"], theirs := ["Bear Cub"], theirLibrary := ["Opt", "Stab"] }
    (gone ++ [.attack ["Krang & Shredder"], .wait .endStep]) fun r => [r.life 1 == 14, exiled r "Opt" == 1],
  p "The Last Ronin" { field := ["Bear Cub"], hand := ["The Last Ronin"], theirs := ["Serra Angel"] } [.cast "The Last Ronin"]
    fun r => [yard r "Bear Cub" == 1, yard r "Serra Angel" == 1, onField r "The Last Ronin" == 1],
  p "The Last Ronin, chapter II" { hand := ["The Last Ronin"], library := ["Opt", "Savannah Lions", "Stab", "Stab", "Bear Cub", "Unsummon"] }
    ([.cast "The Last Ronin"] ++ nextMain ++ [.pick ["Bear Cub"]]) fun r => [inHand r "Bear Cub" == 1, yard r "Savannah Lions" == 1, onTop r 1 == ["Unsummon"]],
  p "The Last Ronin, chapter III" { hand := ["The Last Ronin"], library := ["Bear Cub"] }
    ([.cast "The Last Ronin"] ++ nextMain ++ [.cast "Bear Cub"] ++ nextMain ++ [.attack ["Bear Cub"], .wait .endCombat])
    fun r => [r.life 1 == 15, r.life 0 == 25, r.pt "Bear Cub" == some (5, 5), r.has "Bear Cub" .trample, r.has "Bear Cub" .indestructible, yard r "The Last Ronin" == 1],
  p "The Last Ronin and two attackers" { hand := ["The Last Ronin", "Savannah Lions"], library := ["Bear Cub"] }
    ([.cast "The Last Ronin", .resolve, .cast "Savannah Lions"] ++ nextMain ++ [.cast "Bear Cub"] ++ nextMain ++ [.attack ["Bear Cub", "Savannah Lions"], .wait .endCombat]) fun r => [r.life 1 == 16, r.pt "Bear Cub" == some (2, 2)],
  p "Lessons from Life" { hand := ["Lessons from Life", "Plains"], library := ["Forest", "Opt", "Stab"] } [.play "Plains", .cast "Lessons from Life", .pick ["Forest"]]
    fun r => [landCount r == 17, r.handSize 0 == 2, tappedLands r == 5],
  p "Lessons from Life without a land" { hand := ["Lessons from Life"], library := ["Forest", "Opt", "Stab"] } [.cast "Lessons from Life", .pick []]
    fun r => [landCount r == 15, r.handSize 0 == 3],
  p "Mechanized Ninja Cavalry" { hand := ["Mechanized Ninja Cavalry"] } [.cast "Mechanized Ninja Cavalry"] fun r => [r.pt "Robot" == some (1, 1)],
  p "Mikey & Don, Party Planners" { field := ["Mikey & Don, Party Planners"], hand := ["Crustacean Commando"], library := ["Forest", "Slithering Cryptid", "Bear Cub"] }
    [.play "Forest", .cast "Slithering Cryptid", .resolve, .cast "Crustacean Commando"]
    fun r => [landCount r == 16, r.pt "Slithering Cryptid" == some (3, 4), r.pt "Crustacean Commando" == some (0, 3), onTop r 1 == ["Bear Cub"]],
  -- the Bears have to be drawn first, and get no counter then
  p "Mikey & Don and other creatures" { field := ["Mikey & Don, Party Planners"], library := ["Bear Cub"] } [.cast "Bear Cub"]
    fun r => [r.game.turn == 7, r.pt "Bear Cub" == some (2, 2)],
  p "Mikey & Don are warded" { field := ["Mikey & Don, Party Planners"], theirHand := ["Hero's Downfall"] } []
    (fun r => [onField r "Mikey & Don, Party Planners" == 1, yard r "Hero's Downfall" == 1]) [.cast "Hero's Downfall", .pick ["Mikey & Don, Party Planners"], .no],
  p "Mikey & Leo, Chaos & Order" { field := ["Mikey & Leo, Chaos & Order", "Bear Cub"], hand := ["Saved by the Shell", "Saved by the Shell"] }
    [.cast "Saved by the Shell", .pick ["Bear Cub"], .resolve, .cast "Saved by the Shell", .pick ["Bear Cub"]]
    fun r => [r.pt "Bear Cub" == some (4, 4), r.handSize 0 == 1],
  p "Mikey & Leo and somebody else's creature" { field := ["Mikey & Leo, Chaos & Order"], hand := ["Crustacean Commando"], theirs := ["Bear Cub"] }
    [.cast "Crustacean Commando", .resolve, .use "Mutagen", .pick ["Bear Cub"]] fun r => [r.pt "Bear Cub" == some (3, 3), r.handSize 0 == 0],
  p "Mikey & Leo, a new turn" { field := ["Mikey & Leo, Chaos & Order", "Bear Cub"], hand := ["Saved by the Shell", "Saved by the Shell"] }
    ([.cast "Saved by the Shell", .pick ["Bear Cub"]] ++ theirMain ++ [.cast "Saved by the Shell", .pick ["Bear Cub"]]) fun r => [r.handSize 0 == 2],
  p "Mouser Mark III" { field := ["Mouser Mark III"], theirs := ["Goldvein Pick"] } [] fun r => [!canAttack r "Mouser Mark III"],
  p "Mouser Mark III in company" { field := ["Mouser Mark III", "Goldvein Pick"] } [.attack ["Mouser Mark III"], .wait .endCombat] fun r => [r.life 1 == 18],
  p "The Neutrinos" { field := ["The Neutrinos", "Crustacean Commando", "Bear Cub"] } [.attack ["The Neutrinos"], .pick ["Bear Cub"], .wait .endCombat]
    fun r => [r.life 1 == 15, r.tapped "Bear Cub", r.pt "The Neutrinos" == some (3, 4)],
  p "The Neutrinos attack alone" { field := ["The Neutrinos", "Bear Cub"] } [.attack ["The Neutrinos"], .pick [], .wait .endCombat]
    fun r => [r.life 1 == 18, !r.tapped "Bear Cub"],
  p "Nobody" { field := ["Mouser Foundry"], hand := ["Nobody"], library := ["Opt", "Stab"] } [.cast "Nobody", .pick ["Mouser Foundry"], .pick ["Opt"]]
    fun r => [inHand r "Mouser Foundry" == 1, onField r "Robot" == 1, onTop r 1 == ["Stab"]],
  p "Nobody returns nothing" { field := ["Goldvein Pick"], hand := ["Nobody"], library := ["Opt", "Stab"] } [.cast "Nobody", .pick [], .pick ["Opt"]]
    fun r => [onField r "Goldvein Pick" == 1, onTop r 1 == ["Stab"]],
  p "North Wind Avatar" { hand := ["North Wind Avatar"] } [.cast "North Wind Avatar", .pick ["Serra Angel"]] (fun r => [inHand r "Serra Angel" == 1, r.handSize 0 == 1])
    (fix := besides ["Bear Cub", "Serra Angel"]),
  p "North Wind Avatar, not cast" { field := ["North Wind Avatar"], hand := ["Go Ninja Go"] }
    [.cast "Go Ninja Go", .pick ["mode 0"], .pick ["North Wind Avatar"], .pick ["Serra Angel"]]
    (fun r => [inHand r "Serra Angel" == 0, onField r "North Wind Avatar" == 1]) (fix := besides ["Serra Angel"]) |> cannot,
  p "Pizza Face, Gastromancer" { field := ["Goldvein Pick", "Bear Cub"], hand := ["Pizza Face, Gastromancer", "Unsummon"] }
    (gone ++ [.cast "Pizza Face, Gastromancer", .pick ["Goldvein Pick"], .wait .endStep])
    fun r => [onField r "Food" == 1, r.pt "Goldvein Pick" == some (3, 3), hasType r "Goldvein Pick" .mutant, isA r "Goldvein Pick" .artifact],
  p "Pizza Face and a creature" { field := ["Pizza Face, Gastromancer", "Savannah Lions", "Bear Cub"], hand := ["Unsummon"] }
    (gone ++ [.pick ["Savannah Lions"], .wait .endStep]) fun r => [r.pt "Savannah Lions" == some (5, 4), !hasType r "Savannah Lions" .mutant],
  p "Pizza Face, nobody has left" { field := ["Pizza Face, Gastromancer", "Savannah Lions"] } [.wait .endStep]
    fun r => [r.asked.isEmpty, r.pt "Savannah Lions" == some (2, 1)],
  p "Pizza Face gives 15 life" { field := ["Pizza Face, Gastromancer"] } [.use "Pizza Face, Gastromancer"]
    fun r => [r.life 0 == 35, yard r "Pizza Face, Gastromancer" == 1, tappedLands r == 10],
  p "Punk Frogs" { field := ["Punk Frogs"], theirHand := ["Hero's Downfall"] } [] (fun r => [onField r "Punk Frogs" == 1, yard r "Hero's Downfall" == 1])
    [.cast "Hero's Downfall", .pick ["Punk Frogs"], .no],
  p "Punk Frogs, paid for" { field := ["Punk Frogs"], theirHand := ["Hero's Downfall"] } [] (fun r => [yard r "Punk Frogs" == 1, tappedLands r 1 == 6])
    [.cast "Hero's Downfall", .pick ["Punk Frogs"], .yes] ]

private def gold3 : List Test := [
  p "Putrid Pals" { field := ["Bear Cub"], hand := ["Unsummon", "Putrid Pals"] } (gone ++ [.cast "Putrid Pals"])
    fun r => [r.pt "Putrid Pals" == some (5, 5), r.has "Putrid Pals" .deathtouch],
  p "Putrid Pals, nobody has left" { hand := ["Unsummon", "Putrid Pals"], theirs := ["Bear Cub"] } (gone ++ [.cast "Putrid Pals"])
    fun r => [r.pt "Putrid Pals" == some (3, 3)],
  p "Raph & Leo, Sibling Rivals" { field := ["Raph & Leo, Sibling Rivals", "Bear Cub"] }
    [.attack ["Raph & Leo, Sibling Rivals", "Bear Cub"], .pick ["Raph & Leo, Sibling Rivals", "Bear Cub"], .attack ["Raph & Leo, Sibling Rivals", "Bear Cub"], .wait .main2]
    fun r => [r.life 1 == 12, r.tapped "Bear Cub"],
  p "Raph & Leo untap one" { field := ["Raph & Leo, Sibling Rivals", "Bear Cub"] }
    [.attack ["Raph & Leo, Sibling Rivals", "Bear Cub"], .pick ["Bear Cub"], .attack ["Bear Cub"], .wait .main2] fun r => [r.life 1 == 14],
  p "Raph & Mikey, Troublemakers" { hand := ["Raph & Mikey, Troublemakers"], library := ["Opt", "Forest", "Bear Cub", "Stab"] }
    [.cast "Raph & Mikey, Troublemakers", .resolve, .attack ["Raph & Mikey, Troublemakers"], .wait .endCombat]
    fun r => [r.life 1 == 11, r.tapped "Bear Cub", onTop r 1 == ["Stab"], inLibrary r "Opt" == 1, inLibrary r "Forest" == 1],
  p "Slithering Cryptid" { hand := ["Slithering Cryptid"] } [.cast "Slithering Cryptid"] fun r => [onField r "Mutagen" == 1],
  p "Splinter, Radical Rat" { field := ["Splinter, Radical Rat"], hand := ["Foot Ninjas", "Slithering Cryptid"], theirs := ["Bear Cub"] }
    [.cast "Foot Ninjas", .resolve, .cast "Slithering Cryptid", .resolve, .use "Splinter, Radical Rat", .pick ["Foot Ninjas"]]
    fun r => [r.life 0 == 26, onField r "Mutagen" == 1, !canBlock r "Bear Cub" "Foot Ninjas"],
  p "Splinter and others' Ninjas" { field := ["Splinter, Radical Rat"], theirHand := ["Foot Ninjas"] } theirMain (fun r => [r.life 1 == 23]) [.cast "Foot Ninjas"],
  p "Tainted Treats" { hand := ["Tainted Treats"], theirs := ["Goldvein Pick"] } [.cast "Tainted Treats", .pick ["Goldvein Pick"]]
    fun r => [yard r "Goldvein Pick" == 1, controls r "Food" == 1],
  p "Tainted Treats for more than 4" { hand := ["Tainted Treats"], theirs := ["Serra Angel"] } [.cast "Tainted Treats", .pick ["Serra Angel"]]
    fun r => [yard r "Serra Angel" == 1, onField r "Food" == 0],
  p "Tokka & Rahzar, Terrible Twos" { field := ["Tokka & Rahzar, Terrible Twos"], hand := ["Grounded for Life"], theirs := ["Bear Cub"], theirHand := ["Opt"] }
    [.cast "Grounded for Life", .pick ["Bear Cub"]]
    (fun r => [r.life 0 == 17, r.life 1 == 20, yard r "Opt" == 1, r.has "Tokka & Rahzar, Terrible Twos" .menace]) [.cast "Opt"] (tappedAtFirst "Bear Cub"),
  p "Tokka & Rahzar and somebody else's cheap spell" { field := ["Tokka & Rahzar, Terrible Twos", "Bear Cub"], theirHand := ["Grounded for Life"] } []
    (fun r => [r.life 0 == 20, r.life 1 == 17, yard r "Bear Cub" == 1]) [.cast "Grounded for Life", .pick ["Bear Cub"]] (tappedAtFirst "Bear Cub"),
  p "Tokka & Rahzar can't be countered" { hand := ["Tokka & Rahzar, Terrible Twos"], theirHand := ["Cancel"] } [.cast "Tokka & Rahzar, Terrible Twos"]
    (fun r => [onField r "Tokka & Rahzar, Terrible Twos" == 1, yard r "Cancel" == 1]) [.cast "Cancel"] ]

private def goldRulings : List Test := [
  p "Ruling: Brilliance Unleashed leaves the abilities" { hand := ["Brilliance Unleashed"], yard := ["Hedron Archive"] }
    [.cast "Brilliance Unleashed", .pick ["mode 1"], .pick ["Hedron Archive"], .resolve, .use "Hedron Archive"]
    fun r => [r.handSize 0 == 2, yard r "Hedron Archive" == 1],
  p "Ruling: Don & Leo return something new" { field := ["Don & Leo, Problem Solvers", "Bear Cub", "Goldvein Pick"] }
    [.use "Goldvein Pick", .pick ["Bear Cub"], .pick ["Bear Cub"], .wait .endStep]
    (fun r => [r.pt "Bear Cub" == some (2, 2), r.counters "Bear Cub" .p1p1 == 0, onField r "Goldvein Pick" == 1]) (fix := withCounters "Bear Cub" .p1p1 2),
  p "Ruling: Don & Leo and a token" { field := ["Don & Leo, Problem Solvers"], hand := ["Release the Dogs"] } [.cast "Release the Dogs", .pick ["Dog"], .wait .endStep]
    fun r => [onField r "Dog" == 3],
  -- two attacks, two instances of affinity for the same spell; the Forest and the artifact pay for the rest
  p "Ruling: Don & Raph twice" { field := ["Don & Raph, Hard Science", "Raph & Leo, Sibling Rivals", "Goldvein Pick"], hand := ["Quick Study"] }
    [.attack ["Don & Raph, Hard Science", "Raph & Leo, Sibling Rivals"], .pick ["Don & Raph, Hard Science", "Raph & Leo, Sibling Rivals"], .attack ["Don & Raph, Hard Science"], .wait .main2, .cast "Quick Study"] fun r => [r.life 1 == 14, tappedLands r == 1],
  p "Ruling: Go Ninja Go and counters" { field := ["Bear Cub"], hand := ["Go Ninja Go"] } [.cast "Go Ninja Go", .pick ["mode 0"], .pick ["Bear Cub"]]
    (fun r => [r.pt "Bear Cub" == some (2, 2)]) (fix := withCounters "Bear Cub" .p1p1 2),
  p "Ruling: Krang & Shredder and an X" { field := ["Krang & Shredder", "Bear Cub"], hand := ["Unsummon"], theirLibrary := ["Mutagen Man, Living Ooze"] }
    (gone ++ [.attack ["Krang & Shredder"], .wait .endStep, .pick ["Mutagen Man, Living Ooze"]])
    fun r => [controls r "Mutagen Man, Living Ooze" == 1, onField r "Mutagen" == 0, tappedLands r == 1],
  p "Ruling: Krang & Shredder cast at once" { field := ["Krang & Shredder", "Bear Cub"], hand := ["Unsummon"], theirLibrary := ["Serra Angel"] }
    (gone ++ [.attack ["Krang & Shredder"], .wait .endStep, .pick ["Serra Angel"]]) fun r => [controls r "Serra Angel" == 1, r.game.step == .endStep],
  p "Ruling: the top card is a new one after each play" { field := ["Mikey & Don, Party Planners"], library := ["Slithering Cryptid", "Genghis Frog", "Bear Cub"] }
    [.cast "Slithering Cryptid", .resolve, .cast "Genghis Frog"] fun r => [r.pt "Genghis Frog" == some (2, 4), r.pt "Slithering Cryptid" == some (3, 4)],
  p "Ruling: a creature that enters with a counter draws a card" { field := ["Mikey & Leo, Chaos & Order"], hand := ["Leatherhead, Swamp Stalker"] }
    [.cast "Leatherhead, Swamp Stalker"] fun r => [r.handSize 0 == 1],
  p "Ruling: Mouser Mark III keeps attacking" { field := ["Mouser Mark III", "Goldvein Pick"], hand := ["Disenchant"] }
    [.attack ["Mouser Mark III"], .wait .declareAttackers, .cast "Disenchant", .pick ["Goldvein Pick"], .wait .endCombat]
    fun r => [r.life 1 == 18, yard r "Goldvein Pick" == 1],
  p "Ruling: what The Neutrinos return wasn't declared" { field := ["The Neutrinos", "Slash, Reptile Rampager"] }
    [.attack ["The Neutrinos"], .pick ["Slash, Reptile Rampager"], .wait .endCombat] fun r => [onField r "Mutant" == 0, r.life 1 == 10],
  p "Ruling: The Neutrinos and counters" { field := ["The Neutrinos", "Bear Cub"] } [.attack ["The Neutrinos"], .pick ["Bear Cub"], .wait .endCombat]
    (fun r => [r.pt "Bear Cub" == some (2, 2)]) (fix := withCounters "Bear Cub" .p1p1 2),
  p "Ruling: Nobody without the target" { field := ["Goldvein Pick"], hand := ["Nobody"], library := ["Opt", "Stab"], theirHand := ["Disenchant"] }
    [.cast "Nobody", .pick ["Goldvein Pick"], .pick ["Opt"]] (fun r => [yard r "Goldvein Pick" == 1])
    [.once "Nobody", .cast "Disenchant", .pick ["Goldvein Pick"]] |> cannot,
  p "Ruling: Pizza Face and Equipment" { field := ["Pizza Face, Gastromancer", "Goldvein Pick", "Savannah Lions", "Bear Cub"], hand := ["Unsummon"] }
    ([.use "Goldvein Pick", .pick ["Savannah Lions"], .resolve] ++ gone ++ [.pick ["Goldvein Pick"], .wait .endStep])
    fun r => [r.pt "Savannah Lions" == some (2, 1), r.pt "Goldvein Pick" == some (3, 3)],
  p "Ruling: Pizza Face and a Vehicle" { field := ["Pizza Face, Gastromancer", "Turtle Blimp", "Bear Cub", "Savannah Lions"], hand := ["Unsummon"] }
    (gone ++ [.pick ["Turtle Blimp"], .wait .upkeep, .use "Turtle Blimp", .pick ["Savannah Lions"]])
    fun r => [r.pt "Turtle Blimp" == some (3, 3), r.has "Turtle Blimp" .flying],
  p "Ruling: what Raph & Mikey bring wasn't declared" { field := ["Raph & Mikey, Troublemakers"], library := ["Slash, Reptile Rampager"] }
    [.attack ["Raph & Mikey, Troublemakers"], .wait .endCombat] fun r => [r.life 1 == 6, onField r "Mutant" == 0],
  p "Ruling: Splinter's additional trigger has its own target" { field := ["Splinter, Radical Rat", "Karai, Future of the Foot"], yard := ["Serra Angel", "Bear Cub"] }
    [.attack ["Karai, Future of the Foot"], .pick ["Serra Angel"], .pick ["Bear Cub"], .wait .endCombat]
    fun r => [inHand r "Serra Angel" == 1, inHand r "Bear Cub" == 1],
  p "Ruling: Tainted Treats and an X" { hand := ["Tainted Treats"], theirs := ["Mutagen Man, Living Ooze"] } [.cast "Tainted Treats", .pick ["Mutagen Man, Living Ooze"]]
    fun r => [controls r "Food" == 1],
  p "Ruling: Tokka & Rahzar and an X" { field := ["Tokka & Rahzar, Terrible Twos"], hand := ["Mutagen Man, Living Ooze"] } [.cast "Mutagen Man, Living Ooze", .num 3]
    fun r => [r.life 0 == 20, onField r "Mutagen" == 3],
  p "Ruling: Tokka & Rahzar and a countered spell" { field := ["Tokka & Rahzar, Terrible Twos"], hand := ["Grounded for Life"], theirs := ["Bear Cub"], theirHand := ["Cancel"] } [.cast "Grounded for Life", .pick ["Bear Cub"]]
    (fun r => [r.life 0 == 17, onField r "Bear Cub" == 1, yard r "Grounded for Life" == 1]) [.cast "Cancel"] (tappedAtFirst "Bear Cub") ]

def gold : List Test := gold1 ++ gold2 ++ gold3 ++ goldRulings

end MTG.Test.TMT
