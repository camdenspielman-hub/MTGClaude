import MTG.Test.TRK.Helpers

/-! # Scenarios for Star Trek: red cards -/

namespace MTG.Test.TRK
open MTG.Cards

private def first : List Test := [
  p "Academy Instructor" { field := ["Academy Instructor"], hand := ["Opt", "Bear Cub"] } [.cast "Opt", .resolve, .cast "Bear Cub"]
    fun r => [r.pt "Academy Instructor" == some (1, 3), onField r "Officer" == 1],
  p "Beckett Mariner, Impetuous Ensign" { field := ["Beckett Mariner, Impetuous Ensign"] } [.attack ["Beckett Mariner, Impetuous Ensign"], .wait .main2]
    fun r => [r.life 1 == 18, r.counters "Beckett Mariner, Impetuous Ensign" (.named "promotion") == 1, r.has "Beckett Mariner, Impetuous Ensign" .firstStrike],
  p "Beckett Mariner is promoted" { field := ["Beckett Mariner, Impetuous Ensign"] } [.attack ["Beckett Mariner, Impetuous Ensign"], .wait .main2]
    (fun r => [r.life 1 == 16, r.counters "Beckett Mariner, Impetuous Ensign" (.named "promotion") == 0])
    (fix := withCounters "Beckett Mariner, Impetuous Ensign" (.named "promotion") 2),
  p "Boarding Action" { hand := ["Boarding Action"] } [.cast "Boarding Action"] fun r => [r.pt "Klingon Warrior" == some (2, 1), r.has "Klingon Warrior" .haste],
  p "Boarding Action, beam me up" { field := ["Bear Cub"], yard := ["Boarding Action"] } [.cast "Boarding Action", .pick ["Bear Cub"]]
    fun r => [onField r "Klingon Warrior" == 1, inHand r "Bear Cub" == 1, exiled r "Boarding Action" == 1, tappedLands r == 3],
  p "Brazen Bluff is called" { field := ["Bear Cub"], hand := ["Brazen Bluff", "Bear Cub", "Gilded Lotus"], theirHand := ["Hero's Downfall"] }
    (theirMain ++ [.cast "Brazen Bluff", .pick ["Hero's Downfall"], .pick ["Gilded Lotus"]])
    (fun r => [yard r "Bear Cub" == 1, onField r "Gilded Lotus" == 1, tappedLands r == 2]) [.wait .main1 true, .cast "Hero's Downfall", .pick ["Bear Cub"], .no],
  p "Brazen Bluff works" { field := ["Bear Cub"], hand := ["Brazen Bluff", "Gilded Lotus"], theirHand := ["Hero's Downfall"] }
    (theirMain ++ [.cast "Brazen Bluff", .pick ["Hero's Downfall"]])
    (fun r => [onField r "Bear Cub" == 1, exiled r "Hero's Downfall" == 1, inHand r "Gilded Lotus" == 1])
    [.wait .main1 true, .cast "Hero's Downfall", .pick ["Bear Cub"], .yes],
  cant <| p "Brazen Bluff and a creature" { field := ["Bear Cub"], hand := ["Brazen Bluff", "Fire Elemental"], theirHand := ["Hero's Downfall"] }
    (theirMain ++ [.cast "Brazen Bluff", .pick ["Hero's Downfall"], .pick ["Fire Elemental"]])
    (fun r => [yard r "Bear Cub" == 1, onField r "Fire Elemental" == 0]) [.wait .main1 true, .cast "Hero's Downfall", .pick ["Bear Cub"], .no],
  p "Cantankerous Captain" { field := ["Cantankerous Captain", "Fire Elemental"] } [.pick ["Fire Elemental"], .wait .declareAttackers]
    fun r => [r.pt "Fire Elemental" == some (6, 4), r.has "Fire Elemental" .menace, !r.has "Cantankerous Captain" .menace],
  p "Cantankerous Captain with less power" { field := ["Cantankerous Captain", "Serra Angel"] } [.pick ["Serra Angel"], .wait .declareAttackers]
    fun r => [r.pt "Serra Angel" == some (5, 4), !r.has "Serra Angel" .menace],
  p "Captain James T. Kirk, one choice" { hand := ["Captain James T. Kirk", "Opt"], library := ["Stab"] } [.cast "Captain James T. Kirk", .pick ["mode 0"]]
    fun r => [yard r "Opt" == 1, inHand r "Stab" == 1],
  cant <| p "Captain James T. Kirk, no second choice" { field := ["Bear Cub"], hand := ["Captain James T. Kirk", "Opt"] }
    [.cast "Captain James T. Kirk", .pick ["mode 1", "mode 2"], .pick ["mode 3"]] fun r => [onField r "Officer" == 0, r.handSize 0 ≥ 1],
  p "Captain James T. Kirk, every choice" { field := ["Captain James T. Kirk", "Bear Cub"] }
    [.attack ["Captain James T. Kirk"], .pick ["mode 0", "mode 1", "mode 2"], .wait .main2]
    fun r => [r.handSize 0 == 1, r.pt "Officer" == some (2, 1), r.pt "Bear Cub" == some (3, 2), r.life 1 == 17],
  p "Captain Michael Burnham" { field := ["Captain Michael Burnham"], hand := ["Forest"] } [.play "Forest"]
    fun r => [r.life 1 == 19, r.pt "Captain Michael Burnham" == some (3, 3), r.has "Captain Michael Burnham" .trample],
  p "Captain Michael Burnham, the second land" { field := ["Captain Michael Burnham"], hand := ["Forest", "Final Frontier", "Final Frontier"], library := ["Island", "Swamp"] }
    [.play "Forest", .resolve, .cast "Final Frontier", .pick ["Island"], .resolve, .cast "Final Frontier", .pick ["Swamp"]]
    fun r => [r.life 1 == 17, r.pt "Captain Michael Burnham" == some (4, 4)],
  p "Captain's Tutelage" { field := ["Bear Cub"], hand := ["Captain's Tutelage"] } [.attack ["Bear Cub"], .wait .declareAttackers, .cast "Captain's Tutelage", .pick ["Bear Cub"], .wait .main2]
    fun r => [r.life 1 == 16, r.has "Bear Cub" .firstStrike, r.pt "Bear Cub" == some (4, 2)],
  p "Captain's Tutelage, later" { field := ["Bear Cub"], hand := ["Captain's Tutelage"] } [.cast "Captain's Tutelage", .pick ["Bear Cub"], .wait .endStep, .wait .upkeep]
    fun r => [!r.has "Bear Cub" .firstStrike, r.pt "Bear Cub" == some (4, 2)],
  p "D-7 Battle Cruiser" { field := ["D-7 Battle Cruiser"] } [.attack ["Klingon Warrior"], .wait .main2]
    (fun r => [r.life 1 == 18, !isType r "D-7 Battle Cruiser" .creature]) (fix := charged "D-7 Battle Cruiser" 3),
  p "D-7 Battle Cruiser at the end" { field := ["D-7 Battle Cruiser"] } [.wait .endStep] (fun r => [onField r "Klingon Warrior" == 0]) (fix := charged "D-7 Battle Cruiser" 3),
  p "D-7 Battle Cruiser, only two counters" { field := ["D-7 Battle Cruiser"] } [.wait .main2] (fun r => [onField r "Klingon Warrior" == 0]) (fix := charged "D-7 Battle Cruiser" 2),
  p "D-7 Battle Cruiser flies" { field := ["D-7 Battle Cruiser", "Fire Elemental"] } [.use "D-7 Battle Cruiser", .resolve, .attack ["D-7 Battle Cruiser", "Klingon Warrior"], .wait .main2]
    (fun r => [r.life 1 == 15, r.has "D-7 Battle Cruiser" .flying]) (fix := charged "D-7 Battle Cruiser" 3),
  p "Dahar Master" { field := ["Goldvein Pick"], hand := ["Dahar Master"], theirs := ["Bear Cub"] } [.cast "Dahar Master", .yes, .pick ["Goldvein Pick"], .pick ["Bear Cub"]]
    fun r => [yard r "Goldvein Pick" == 1, yard r "Bear Cub" == 1],
  p "Dahar Master keeps the peace" { field := ["Goldvein Pick"], hand := ["Dahar Master"] } [.cast "Dahar Master", .no] fun r => [onField r "Goldvein Pick" == 1, r.life 1 == 20],
  p "Dominion Infiltration" { hand := ["Dominion Infiltration"], theirs := ["Serra Angel", "Bear Cub", "Savannah Lions"] }
    [.cast "Dominion Infiltration", .num 2, .pick ["Serra Angel", "Bear Cub"], .resolve, .attack ["Serra Angel", "Bear Cub"], .wait .main2]
    fun r => [r.life 1 == 14, controls r 1 "Savannah Lions" == 1],
  p "Dominion Infiltration changes the copies" { hand := ["Dominion Infiltration"], theirs := ["Serra Angel", "Bear Cub"] }
    [.cast "Dominion Infiltration", .num 1, .pick ["Bear Cub"]]
    fun r => [controls r 0 "Serra Angel" == 0, controls r 1 "Bear Cub" == 1, controls r 0 "Bear Cub" == 1, (r.named .battlefield "Bear Cub" (some 0)).all fun o => (r.game.env.chars o).hasSubtype (.creature .borg)],
  p "Dominion Infiltration at the end" { hand := ["Dominion Infiltration"], theirs := ["Serra Angel", "Bear Cub"] }
    [.cast "Dominion Infiltration", .num 2, .pick ["Serra Angel", "Bear Cub"], .wait .endStep] fun r => [onField r "Serra Angel" == 1, onField r "Bear Cub" == 1, r.game.exile.length == 0],
  p "Encounter the Unknown in peace" { hand := ["Encounter the Unknown"], library := ["Bear Cub", "Forest"] }
    ([.cast "Encounter the Unknown", .pick ["mode 0"]] ++ nextMain ++ [.cast "Bear Cub", .resolve, .play "Forest"]) fun r => [onField r "Bear Cub" == 1, landCount r == 16, r.game.turn == 7],
  p "Encounter the Unknown, shooting" { field := ["Bear Cub"], hand := ["Encounter the Unknown"], theirs := ["Savannah Lions", "Serra Angel"] }
    [.cast "Encounter the Unknown", .pick ["mode 1"]] fun r => [yard r "Bear Cub" == 1, yard r "Savannah Lions" == 1, onField r "Serra Angel" == 1, r.life 0 == 18, r.life 1 == 18],
  p "Erica Ortegas, Plucky Pilot" { hand := ["Erica Ortegas, Plucky Pilot", "Bajor"] } [.cast "Erica Ortegas, Plucky Pilot", .resolve, .attack ["Erica Ortegas, Plucky Pilot"], .yes, .pick ["Bajor"], .wait .main2]
    fun r => [onField r "Bajor" == 1, r.life 0 == 21, r.life 1 == 17],
  p "Erica Ortegas flies back" { field := ["Erica Ortegas, Plucky Pilot"], hand := ["Bajor"] } [.attack ["Erica Ortegas, Plucky Pilot"], .yes, .pick ["Bajor"], .wait .endStep, .pick ["Forest"]]
    fun r => [onField r "Bajor" == 1, inHand r "Forest" == 1],
  p "Erica Ortegas doesn't land" { field := ["Erica Ortegas, Plucky Pilot"], hand := ["Bajor"] } [.attack ["Erica Ortegas, Plucky Pilot"], .no, .wait .endStep]
    fun r => [inHand r "Bajor" == 1, landCount r == 15] ]

private def second : List Test := [
  p "Exploratory Mission" { field := ["Exploratory Mission"], hand := ["Forest"], library := ["Plains", "Bear Cub", "Opt"] } [.play "Forest", .resolve, .cast "Bear Cub"]
    fun r => [r.counters "Exploratory Mission" quest == 1, onField r "Bear Cub" == 1, exiled r "Plains" == 1, onTop r 1 == ["Opt"]],
  p "Exploratory Mission, the fifth counter" { field := ["Exploratory Mission"], hand := ["Mountain"], library := ["Fire Elemental", "Opt"], noLands := true } [.play "Mountain"]
    (fun r => [r.counters "Exploratory Mission" quest == 5, (r.game.player 0).mana.length == 2]) (fix := withCounters "Exploratory Mission" quest 4),
  p "Genesis Effect" { hand := ["Genesis Effect"], theirs := ["Serra Angel"] } [.cast "Genesis Effect", .pick ["Serra Angel"], .pick ["Plains"]]
    fun r => [yard r "Serra Angel" == 1, yard r "Plains" == 1, onField r "New Planet" == 1, r.tapped "New Planet"],
  p "Horta" { hand := ["Horta"] } [.cast "Horta"] fun r => [r.pt "Horta" == some (7, 6), r.has "Horta" .trample],
  p "Horta, landcycling" { hand := ["Horta"], library := ["Opt", "Mountain"] } [.use "Horta", .pick ["Mountain"]] fun r => [inHand r "Mountain" == 1, yard r "Horta" == 1],
  p "Infinite Diversity" { field := ["Bear Cub", "Serra Angel", "Vexing Drone"], hand := ["Infinite Diversity"], yard := ["Boltwave", "Bear Cub"] }
    [.cast "Infinite Diversity", .pick ["Boltwave"], .pick ["Boltwave"], .pick ["Boltwave"]]
    fun r => [r.life 1 == 14, exiled r "Boltwave" == 1, exiled r "Infinite Diversity" == 1, tappedLands r == 9],
  p "Khaaaaaaaaaaaannn!" { hand := ["Khaaaaaaaaaaaannn!"], theirs := ["Serra Angel"] } [.cast "Khaaaaaaaaaaaannn!", .num 2, .pick ["Serra Angel"]] fun r => [exiled r "Serra Angel" == 1],
  p "Khan, Despot by Design" { field := ["Savannah Lions"], hand := ["Khan, Despot by Design"], theirs := ["Savannah Lions", "Bear Cub"] } [.cast "Khan, Despot by Design"]
    fun r => [r.life 1 == 19, controls r 1 "Savannah Lions" == 0, controls r 0 "Savannah Lions" == 1, damageOn r "Bear Cub" == [1], r.has "Khan, Despot by Design" .trample],
  p "La'An Noonien-Singh, Security" { field := ["La'An Noonien-Singh, Security", "Serra Angel"], theirs := ["Gigantosaurus", "Bear Cub"] }
    [.attack ["La'An Noonien-Singh, Security"], .pick ["Gigantosaurus"], .wait .main2]
    (fun r => [!canBlock r "Gigantosaurus" "La'An Noonien-Singh, Security", yard r "Bear Cub" == 1, r.life 1 == 20]) [.block [("Bear Cub", "La'An Noonien-Singh, Security")]],
  p "La'An without enough power" { field := ["La'An Noonien-Singh, Security"], theirs := ["Gigantosaurus"] } [.attack ["La'An Noonien-Singh, Security"], .wait .main2]
    (fun r => [yard r "La'An Noonien-Singh, Security" == 1]) [.block [("Gigantosaurus", "La'An Noonien-Singh, Security")]],
  p "Lwaxana Troi, Charming Guest" { field := ["Lwaxana Troi, Charming Guest", "Ajani's Pridemate", "Neelix, Moral Support"], hand := ["Moment of Triumph"] }
    [.use "Lwaxana Troi, Charming Guest", .pick ["Neelix, Moral Support"], .resolve, .cast "Moment of Triumph", .pick ["Lwaxana Troi, Charming Guest"]]
    fun r => [r.counters "Neelix, Moral Support" .p1p1 == 2, r.counters "Ajani's Pridemate" .p1p1 == 1],
  p "Lwaxana Troi stays tapped" { field := ["Lwaxana Troi, Charming Guest", "Neelix, Moral Support"], hand := ["Moment of Triumph"] }
    [.use "Lwaxana Troi, Charming Guest", .pick ["Neelix, Moral Support"], .resolve, .wait .endStep, .pick ["Lwaxana Troi, Charming Guest"], .wait .main1 true,
      .cast "Moment of Triumph", .pick ["Neelix, Moral Support"]]
    fun r => [r.tapped "Lwaxana Troi, Charming Guest", r.counters "Neelix, Moral Support" .p1p1 == 2],
  p "Lwaxana Troi untaps" { field := ["Lwaxana Troi, Charming Guest", "Neelix, Moral Support"], hand := ["Moment of Triumph"] }
    ([.use "Lwaxana Troi, Charming Guest", .pick ["Neelix, Moral Support"], .resolve] ++ nextMain ++ [.cast "Moment of Triumph", .pick ["Neelix, Moral Support"]])
    fun r => [!r.tapped "Lwaxana Troi, Charming Guest", r.counters "Neelix, Moral Support" .p1p1 == 1],
  p "Munitions Enthusiast" { field := ["Munitions Enthusiast"], hand := ["Stab"], theirs := ["Savannah Lions"] } [.cast "Stab", .pick ["Munitions Enthusiast"], .pick ["Savannah Lions"]]
    fun r => [yard r "Savannah Lions" == 1],
  p "The Naked Time" { hand := ["The Naked Time", "Bear Cub"], library := ["Opt", "Mountain", "Wastes", "Wastes"] }
    ([.cast "The Naked Time", .pick ["Mountain"]] ++ nextMain ++ [.resolve, .cast "Bear Cub"])
    fun r => [landCount r == 16, r.pt "Bear Cub" == some (3, 3), r.has "Bear Cub" .haste],
  p "The Naked Time ends" { field := ["Bajor"], hand := ["The Naked Time"], library := ["Opt"] }
    ([.cast "The Naked Time"] ++ nextMain ++ nextMain ++ [.pick ["Bajor"]]) fun r => [yard r "Bajor" == 1, landCount r == 15, yard r "The Naked Time" == 1],
  p "Pah-Wraith" { field := ["Bear Cub"], hand := ["Pah-Wraith"] } [.cast "Pah-Wraith", .resolve, .attack ["Pah-Wraith", "Bear Cub"], .wait .main2]
    fun r => [r.life 1 == 4, r.pt "Pah-Wraith" == some (9, 4), r.has "Pah-Wraith" .firstStrike],
  p "Perils of the Past, use" { field := ["Bear Cub"], hand := ["Perils of the Past"] } [.cast "Perils of the Past", .pick ["mode 0"], .pick ["Bear Cub"]] fun r => [r.pt "Bear Cub" == some (5, 4)],
  p "Perils of the Past, destroy" { hand := ["Perils of the Past"], theirs := ["Bear Cub", "Goldvein Pick"] } [.cast "Perils of the Past", .pick ["mode 1"], .pick ["Goldvein Pick"]]
    fun r => [yard r "Goldvein Pick" == 1],
  p "Planetary Bombardment" { hand := ["Planetary Bombardment"], theirs := ["Serra Angel"] } [.cast "Planetary Bombardment", .pick ["Serra Angel"]] fun r => [damageOn r "Serra Angel" == [2]],
  p "Planetary Bombardment after a death" { hand := ["Planetary Bombardment", "Stab"], theirs := ["Serra Angel", "Bear Cub"] }
    [.cast "Stab", .pick ["Bear Cub"], .resolve, .cast "Planetary Bombardment", .pick ["Serra Angel"]] fun r => [yard r "Serra Angel" == 1],
  p "Planetary Patrol" { field := ["Planetary Patrol"], hand := ["Forest"] } [.play "Forest"] fun r => [r.pt "Planetary Patrol" == some (3, 3)],
  p "Plasma Cascade" { hand := ["Plasma Cascade", "Opt"], library := ["Stab"] } [.cast "Plasma Cascade", .pick ["player 1"], .yes]
    fun r => [r.life 1 == 17, yard r "Opt" == 1, inHand r "Stab" == 1],
  p "Plasma Cascade, no discard" { hand := ["Plasma Cascade", "Opt"] } [.cast "Plasma Cascade", .pick ["player 1"], .no] fun r => [r.life 1 == 17, inHand r "Opt" == 1, r.handSize 0 == 1],
  p "Q, Stacking the Deck" { hand := ["Q, Stacking the Deck", "Opt", "Forest"], library := ["Forest", "Boltwave", "Stab"] }
    [.cast "Q, Stacking the Deck", .resolve, .use "Boltwave", .pick ["Forest"], .pick ["Boltwave"]]
    fun r => [r.life 1 == 17, exiled r "Boltwave" == 1, exiled r "Forest" == 2, inHand r "Opt" == 1, tappedLands r == 5, onTop r 1 == ["Stab"]],
  p "Q plays again" { field := ["Mountain"], hand := ["Q, Stacking the Deck", "Opt", "Forest"], library := ["Boltwave"] }
    [.cast "Q, Stacking the Deck", .resolve, .use "Boltwave", .pick ["Forest"], .pick ["Boltwave"], .resolve, .use "Boltwave", .pick ["Opt"], .pick ["Boltwave"]]
    fun r => [r.life 1 == 14, tappedLands r == 6],
  p "Q on the other player's turn" { hand := ["Q, Stacking the Deck", "Opt"], library := ["Boltwave"] }
    [.cast "Q, Stacking the Deck", .resolve, .wait .endStep, .wait .upkeep, .use "Boltwave", .pick ["Opt"], .pick ["Boltwave"]] fun r => [r.life 1 == 17, r.game.turn == 7],
  p "Quark, Humble Proprietor" { field := ["Quark, Humble Proprietor"] } (nextUpkeep ++ [.wait .main1 true])
    fun r => [onField r "Treasure" == 2],
  p "Quark can't spend a Treasure" { field := ["Quark, Humble Proprietor", "Automated Warfare System"] } (nextMain ++ [.attack ["Automated Warfare System"], .yes, .wait .main2])
    fun r => [onField r "Treasure" == 2, yard r "Quark, Humble Proprietor" == 1],
  p "Quark's Treasures don't pay" { field := ["Quark, Humble Proprietor"], hand := ["Savannah Lions"], noLands := true } (nextMain ++ [.cast "Savannah Lions", .resolve])
    fun r => [onField r "Treasure" == 2, inHand r "Savannah Lions" == 1] ]

private def third : List Test := [
  p "Ravenous Cosmozoan" { hand := ["Ravenous Cosmozoan"], yard := ["Opt", "Goldvein Pick", "Phyrexian Arena", "Bear Cub", "Forest"] } [.cast "Ravenous Cosmozoan"]
    fun r => [tappedLands r == 3, r.has "Ravenous Cosmozoan" .flying, r.has "Ravenous Cosmozoan" .haste],
  p "Reckless Impulse" { hand := ["Reckless Impulse"], library := ["Bear Cub", "Forest", "Opt"] }
    ([.cast "Reckless Impulse", .resolve, .play "Forest"] ++ nextMain ++ [.cast "Bear Cub"]) fun r => [onField r "Bear Cub" == 1, landCount r == 16, r.game.turn == 7],
  p "Red Alert!" { field := ["Bear Cub"], hand := ["Red Alert!"], theirs := ["Savannah Lions"] } (attacked ++ [.cast "Red Alert!"])
    (fun r => [tappedLands r == 1, r.pt "Bear Cub" == some (4, 2), r.pt "Savannah Lions" == some (2, 1)]) (theirAttack ["Savannah Lions"]),
  p "Red Alert! at full price" { field := ["Bear Cub"], hand := ["Red Alert!"] } [.attack ["Bear Cub"], .wait .declareAttackers, .cast "Red Alert!", .wait .main2] fun r => [tappedLands r == 3, r.life 1 == 16],
  p "Sarcophagus, Ship of the Dead" { field := ["Sarcophagus, Ship of the Dead", "Bear Cub"], hand := ["Stab"], theirs := ["Savannah Lions"] } [.cast "Stab", .pick ["Savannah Lions"]]
    fun r => [r.counters "Sarcophagus, Ship of the Dead" charge == 1, r.pt "Bear Cub" == some (3, 2)],
  p "Sarcophagus is a creature" { field := ["Sarcophagus, Ship of the Dead", "Bear Cub"], hand := ["Stab"], theirs := ["Savannah Lions"] } [.cast "Stab", .pick ["Savannah Lions"]]
    (fun r => [r.counters "Sarcophagus, Ship of the Dead" charge == 10, r.pt "Sarcophagus, Ship of the Dead" == some (4, 4), r.has "Sarcophagus, Ship of the Dead" .flying])
    (fix := charged "Sarcophagus, Ship of the Dead" 10),
  p "Savvy Profiteer" { field := ["Savvy Profiteer"] } [.use "Savvy Profiteer"] fun r => [onField r "Treasure" == 1, tappedLands r == 3, r.tapped "Savvy Profiteer"],
  p "Savvy Profiteer's mana" { field := ["Savvy Profiteer"], hand := ["Starfleet Security"], noLands := true } [.cast "Starfleet Security"] fun r => [onField r "Starfleet Security" == 1, r.tapped "Savvy Profiteer"],
  p "Silicate Surveyor" { hand := ["Silicate Surveyor"], library := ["Bear Cub"] } ([.cast "Silicate Surveyor", .resolve] ++ nextMain ++ [.cast "Bear Cub"])
    fun r => [onField r "Bear Cub" == 1, r.has "Silicate Surveyor" .reach, r.game.turn == 7],
  p "Starfleet Security" { hand := ["Starfleet Security", "Stab"] } [.cast "Starfleet Security", .resolve, .attack ["Starfleet Security"], .wait .main2, .cast "Stab", .pick ["Starfleet Security"]]
    fun r => [r.life 1 == 19, onField r "Clue" == 1],
  p "Starfleet Security on the other player's turn" { field := ["Starfleet Security"], hand := ["Stab"] } [.wait .endStep, .wait .upkeep, .cast "Stab", .pick ["Starfleet Security"]]
    fun r => [yard r "Starfleet Security" == 1, onField r "Clue" == 0],
  p "Tal Shiar Analyst" { field := ["Tal Shiar Analyst"], hand := ["Opt", "Bear Cub"] } [.use "Tal Shiar Analyst", .resolve, .cast "Opt", .resolve, .use "Tal Shiar Analyst", .resolve, .cast "Bear Cub"]
    fun r => [r.life 1 == 18, r.tapped "Tal Shiar Analyst"],
  p "Targ Wrangler" { field := ["Targ Wrangler", "Goldvein Pick"] } [.attack ["Targ Wrangler"], .wait .endStep, .pick ["Goldvein Pick"]]
    fun r => [r.life 1 == 15, yard r "Goldvein Pick" == 1, r.has "Targ Wrangler" .menace],
  p "Targ Wrangler rests" { field := ["Targ Wrangler", "Goldvein Pick"] } [.wait .endStep] fun r => [onField r "Goldvein Pick" == 1, onField r "Targ Wrangler" == 1],
  p "Tasha Yar, Out of Time" { hand := ["Tasha Yar, Out of Time", "Stab"], library := ["Bear Cub"] }
    [.cast "Tasha Yar, Out of Time", .resolve, .attack ["Tasha Yar, Out of Time"], .wait .main2, .cast "Stab", .pick ["Tasha Yar, Out of Time"], .resolve, .cast "Bear Cub"]
    fun r => [r.life 1 == 18, onField r "Bear Cub" == 1],
  p "Tasha Yar's second time" { yard := ["Tasha Yar, Out of Time"], library := ["Opt"] } [.use "Tasha Yar, Out of Time", .resolve, .attack ["Tasha Yar, Out of Time"], .wait .endStep]
    fun r => [r.life 1 == 18, onField r "Tasha Yar, Out of Time" == 0, exiled r "Tasha Yar, Out of Time" == 1, exiled r "Opt" == 1],
  p "Test of Identity, Klingon" { field := ["Munitions Enthusiast"], hand := ["Test of Identity"] }
    [.cast "Test of Identity", .pick ["mode 0"], .pick ["Munitions Enthusiast"], .resolve, .attack ["Munitions Enthusiast"], .wait .main2] fun r => [r.life 1 == 12, r.pt "Munitions Enthusiast" == some (4, 3)],
  p "Test of Identity, Starfleet" { hand := ["Test of Identity", "Opt"] } [.cast "Test of Identity", .pick ["mode 1"]] fun r => [r.handSize 0 == 2, yard r "Opt" == 1],
  p "Test of Identity with an empty hand" { hand := ["Test of Identity"] } [.cast "Test of Identity", .pick ["mode 1"]] fun r => [r.handSize 0 == 0],
  p "Transporter Malfunction" { hand := ["Transporter Malfunction"], theirs := ["Bear Cub"] } [.cast "Transporter Malfunction", .pick ["Bear Cub"]] fun r => [yard r "Bear Cub" == 1],
  p "Transporter Malfunction, beam me up" { field := ["Bear Cub"], yard := ["Transporter Malfunction"] } [.cast "Transporter Malfunction", .pick ["player 1"]]
    fun r => [r.life 1 == 17, inHand r "Bear Cub" == 1, exiled r "Transporter Malfunction" == 1, tappedLands r == 6],
  p "Will Riker, First in the Field" { field := ["Will Riker, First in the Field"], library := ["Opt", "Bajor", "Stab", "Vulcan", "Bear Cub"] } [.wait .declareAttackers]
    fun r => [onField r "Bajor" == 1, onField r "Vulcan" == 1, r.life 0 == 22, onTop r 1 == ["Bear Cub"], inLibrary r "Opt" == 1],
  p "Will Riker at the end" { field := ["Will Riker, First in the Field"], library := ["Bajor", "Vulcan"] } [.wait .endStep] fun r => [yard r "Bajor" == 1, yard r "Vulcan" == 1, landCount r == 15],
  p "Worf, Intelligence Contractor" { hand := ["Worf, Intelligence Contractor"], theirs := ["Bear Cub", "Serra Angel"] }
    [.cast "Worf, Intelligence Contractor", .pick ["Bear Cub"], .resolve, .attack ["Bear Cub"], .wait .main2]
    (fun r => [controls r 0 "Bear Cub" == 1, r.life 1 == 18, hasType r "Bear Cub" .warrior, hasType r "Bear Cub" .bear]) (fix := tappedAtFirst "Bear Cub"),
  p "Worf gives it back" { hand := ["Worf, Intelligence Contractor"], theirs := ["Bear Cub"] } [.cast "Worf, Intelligence Contractor", .pick ["Bear Cub"], .wait .endStep, .wait .upkeep]
    fun r => [controls r 1 "Bear Cub" == 1, !hasType r "Bear Cub" .warrior],
  p "The Wrath of Khan" { hand := ["The Wrath of Khan"], theirs := ["Gigantosaurus"] } [.cast "The Wrath of Khan", .pick ["Gigantosaurus"], .resolve, .attack ["Gigantosaurus"], .wait .main2]
    fun r => [r.life 1 == 10, damageOn r "Gigantosaurus" == [4]],
  p "The Wrath of Khan goes on" { hand := ["The Wrath of Khan", "Opt"], theirs := ["Bear Cub", "Goldvein Pick"] }
    ([.cast "The Wrath of Khan", .pick ["Bear Cub"]] ++ nextMain ++ [.yes, .pick ["Opt"]] ++ nextMain)
    (fun r => [yard r "Bear Cub" == 1, exiled r "Opt" == 1, r.handSize 0 == 3, yard r "Goldvein Pick" == 1, yard r "The Wrath of Khan" == 1]) [.pick ["Goldvein Pick"]] ]

def red : List Test := first ++ second ++ third

end MTG.Test.TRK
