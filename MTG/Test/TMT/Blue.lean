import MTG.Test.TMT.White

/-! # Scenarios for Teenage Mutant Ninja Turtles: blue cards -/

namespace MTG.Test.TMT
open MTG.Cards

/-- How many cards there are in a library. -/
def libSize (r : Result) (p : PlayerId := 0) : Nat := (r.game.player p).library.length
/-- Card types and colors of the first permanent with this name. -/
def isA (r : Result) (n : String) (t : CardType) : Bool := (r.named .battlefield n).any fun o => (r.game.env.chars o).hasType t
def colorsOf (r : Result) (n : String) : List Color := (r.named .battlefield n).head?.elim [] fun o => (r.game.env.chars o).colors
def isAttacking (r : Result) (n : String) : Bool := (r.named .battlefield n).any fun o => r.game.combat.attackers.any (·.obj == o)

private def blue1 : List Test := [
  p "April O'Neil, Hacktivist" { field := ["April O'Neil, Hacktivist", "Bear Cub"], hand := ["Buzz Bots", "Stab", "Unsummon"] }
    [.cast "Buzz Bots", .resolve, .cast "Stab", .pick ["Bear Cub"], .resolve, .cast "Unsummon", .pick ["Buzz Bots"], .wait .endStep] fun r => [r.handSize 0 == 4],
  p "April O'Neil, Hacktivist, idle" { field := ["April O'Neil, Hacktivist"], hand := ["Buzz Bots"] } [.wait .endStep] fun r => [r.handSize 0 == 1],
  p "April O'Neil, Hacktivist, and what others cast" { field := ["April O'Neil, Hacktivist"], hand := ["Buzz Bots"], theirHand := ["Opt"] } [.wait .endStep]
    (fun r => [r.handSize 0 == 1, yard r "Opt" == 1]) [.cast "Opt"],
  p "April, Reporter of the Weird" { field := ["April, Reporter of the Weird"], hand := ["Stab"] }
    [.attack ["April, Reporter of the Weird"], .pick ["Stab"], .wait .endCombat]
    fun r => [r.life 1 == 18, r.handSize 0 == 2, yard r "Stab" == 1],
  p "Bespoke Bō" { hand := ["Bespoke Bō"], field := ["Bear Cub"], theirs := ["Phyrexian Arena"] }
    [.cast "Bespoke Bō", .pick ["Phyrexian Arena"], .resolve, .use "Bespoke Bō", .pick ["Bear Cub"]]
    fun r => [inHand r "Phyrexian Arena" 1 == 1, r.pt "Bear Cub" == some (4, 3), r.has "Bear Cub" .vigilance],
  p "Bespoke Bō returns nothing" { hand := ["Bespoke Bō"], theirs := ["Phyrexian Arena"] } [.cast "Bespoke Bō", .pick []]
    fun r => [onField r "Phyrexian Arena" == 1, onField r "Bespoke Bō" == 1],
  p "Buzz Bots" { field := ["Buzz Bots"], hand := ["Stab"] } [.cast "Stab", .pick ["Buzz Bots"]] fun r => [r.handSize 0 == 1, yard r "Buzz Bots" == 1],
  p "Crustacean Commando" { hand := ["Crustacean Commando"] } [.cast "Crustacean Commando", .resolve, .use "Mutagen", .pick ["Crustacean Commando"]]
    fun r => [r.pt "Crustacean Commando" == some (1, 4), onField r "Mutagen" == 0, tappedLands r == 3],
  p "Does Machines" { hand := ["Does Machines", "Serra Angel"], library := ["Opt", "Stab", "Unsummon", "Bear Cub"] }
    [.cast "Does Machines", .pick ["Serra Angel", "Bear Cub"]]
    fun r => [yard r "Opt" == 1, yard r "Stab" == 1, inHand r "Unsummon" == 1, r.handSize 0 == 1, yard r "Serra Angel" == 1],
  p "Does Machines, level 2" { field := ["Does Machines"], yard := ["Goldvein Pick", "Buzz Bots", "Meteor Golem", "Bear Cub"] }
    [.use "Does Machines", .pick ["Goldvein Pick", "Buzz Bots"]]
    fun r => [inHand r "Goldvein Pick" == 1, inHand r "Buzz Bots" == 1, yard r "Bear Cub" == 1, r.handSize 0 == 2],
  p "Does Machines, level 3" { field := ["Does Machines", "Goldvein Pick"] }
    [.use "Does Machines", .resolve, .use "Does Machines", .wait .beginCombat, .pick ["Goldvein Pick"], .wait .main2]
    fun r => [r.pt "Goldvein Pick" == some (3, 3), isA r "Goldvein Pick" .artifact, hasType r "Goldvein Pick" .robot, r.handSize 0 == 0],
  p "Does Machines, level 3, on a creature" { field := ["Does Machines", "Gleaming Barrier"] }
    [.use "Does Machines", .resolve, .use "Does Machines", .pick ["Gleaming Barrier"], .wait .main2]
    fun r => [r.pt "Gleaming Barrier" == some (3, 7), !hasType r "Gleaming Barrier" .robot],
  p "Donatello, Gadget Master" { field := ["Donatello, Gadget Master", "Goldvein Pick"], theirs := ["Meteor Golem"] }
    [.attack ["Donatello, Gadget Master"], .pick ["Goldvein Pick"], .wait .endCombat]
    fun r => [controls r "Goldvein Pick" == 2, onField r "Meteor Golem" == 1],
  p "Donatello, Gadget Master, sneaking" { field := ["Bear Cub", "Goldvein Pick"], hand := ["Donatello, Gadget Master"] }
    (sneakIn "Donatello, Gadget Master" ++ [.pick ["Goldvein Pick"], .wait .endCombat])
    fun r => [controls r "Goldvein Pick" == 2, r.life 1 == 17, tappedLands r == 2],
  p "Donatello, Mutant Mechanic" { field := ["Donatello, Mutant Mechanic", "Goldvein Pick"] }
    [.use "Donatello, Mutant Mechanic", .pick ["Goldvein Pick"], .resolve, .attack ["Goldvein Pick"], .wait .endCombat]
    fun r => [r.life 1 == 17, r.tapped "Donatello, Mutant Mechanic", hasType r "Goldvein Pick" .robot],
  p "Donatello, Mutant Mechanic, on a creature" { field := ["Donatello, Mutant Mechanic", "Gleaming Barrier"] }
    [.use "Donatello, Mutant Mechanic", .pick ["Gleaming Barrier"]]
    fun r => [r.pt "Gleaming Barrier" == some (3, 7), !hasType r "Gleaming Barrier" .robot],
  p "Donatello, Mutant Mechanic, saves the counters" { field := ["Donatello, Mutant Mechanic", "Weather Maker", "Bear Cub"], hand := ["Disenchant"] }
    [.cast "Disenchant", .pick ["Weather Maker"], .pick ["Bear Cub"]] (fun r => [r.counters "Bear Cub" (.named "charge") == 3, yard r "Weather Maker" == 1])
    (fix := withCounters "Weather Maker" (.named "charge") 3),
  p "Donatello, Mutant Mechanic, without counters" { field := ["Donatello, Mutant Mechanic", "Weather Maker", "Bear Cub"], hand := ["Disenchant"] }
    [.cast "Disenchant", .pick ["Weather Maker"]] fun r => [r.asked == [0], yard r "Weather Maker" == 1],
  p "Donatello, Turtle Techie" { field := ["Goldvein Pick"], hand := ["Donatello, Turtle Techie"] } [.cast "Donatello, Turtle Techie"] fun r => [r.handSize 0 == 1],
  p "Donatello, Turtle Techie, without an artifact" { theirs := ["Goldvein Pick"], hand := ["Donatello, Turtle Techie"] } [.cast "Donatello, Turtle Techie"]
    fun r => [r.handSize 0 == 0],
  p "Donatello, Way with Machines" { field := ["Donatello, Way with Machines"], hand := ["Goldvein Pick", "Crustacean Commando"], theirHand := ["Goldvein Pick"] }
    ([.cast "Goldvein Pick", .resolve, .cast "Crustacean Commando"] ++ theirMain)
    (fun r => [r.pt "Donatello, Way with Machines" == some (3, 4), controls r "Goldvein Pick" 1 == 1]) [.cast "Goldvein Pick"],
  p "Donatello's Technique" { hand := ["Donatello's Technique"] } [.cast "Donatello's Technique"] fun r => [r.handSize 0 == 2, tappedLands r == 3],
  p "Donatello's Technique, sneaking" { field := ["Bear Cub"], hand := ["Donatello's Technique"] } (sneakIn "Donatello's Technique")
    fun r => [r.handSize 0 == 3, tappedLands r == 1],
  p "Fugitive Droid" { hand := ["Fugitive Droid"], theirs := ["Bear Cub"] } [.cast "Fugitive Droid"] fun r => [!canBlock r "Bear Cub" "Fugitive Droid"],
  p "Fugitive Droid, later" { hand := ["Fugitive Droid"], theirs := ["Bear Cub"] } [.cast "Fugitive Droid", .wait .upkeep]
    fun r => [canBlock r "Bear Cub" "Fugitive Droid"],
  p "Fugitive Droid and a token" { field := ["Fugitive Droid"], hand := ["Crustacean Commando"], theirs := ["Bear Cub"] } [.cast "Crustacean Commando"]
    fun r => [!canBlock r "Bear Cub" "Fugitive Droid"],
  p "Fugitive Droid and somebody else's artifact" { field := ["Fugitive Droid"], theirs := ["Bear Cub"], theirHand := ["Buzz Bots"] } theirMain
    (fun r => [onField r "Buzz Bots" == 1, canBlock r "Bear Cub" "Fugitive Droid"]) [.cast "Buzz Bots"],
  p "Fugitive Droid protects" { field := ["Fugitive Droid", "Bear Cub"], theirHand := ["Stab"] } [.use "Fugitive Droid", .pick ["Stab"]]
    (fun r => [r.pt "Bear Cub" == some (2, 2), yard r "Stab" == 1, yard r "Fugitive Droid" == 1]) [.cast "Stab", .pick ["Bear Cub"]],
  cannot <| p "Fugitive Droid doesn't protect players" { field := ["Fugitive Droid", "Bear Cub"], theirHand := ["Burst Lightning"] } [.use "Fugitive Droid"]
    (fun r => [r.life 0 == 18, onField r "Fugitive Droid" == 1]) [.cast "Burst Lightning", .no, .pick ["player 0"]] ]

private def blue2 : List Test := [
  p "Kitsune, Dragon's Daughter" { field := ["Bear Cub"], hand := ["Kitsune, Dragon's Daughter"], theirs := ["Serra Angel"] }
    [.cast "Kitsune, Dragon's Daughter", .pick ["Bear Cub"], .pick ["Serra Angel"], .yes]
    fun r => [controls r "Serra Angel" == 1, controls r "Bear Cub" 1 == 1, controls r "Kitsune, Dragon's Daughter" == 1],
  p "Kitsune, nobody to exchange with" { hand := ["Kitsune, Dragon's Daughter"], theirs := ["Serra Angel", "Bear Cub"] } [.cast "Kitsune, Dragon's Daughter"]
    fun r => [controls r "Serra Angel" 1 == 1, controls r "Bear Cub" 1 == 1, r.game.stack.isEmpty],
  p "Kitsune attacks" { field := ["Kitsune, Dragon's Daughter", "Bear Cub"], theirs := ["Serra Angel"] }
    [.attack ["Kitsune, Dragon's Daughter"], .pick ["Serra Angel"], .pick ["Bear Cub"], .yes, .wait .endCombat]
    fun r => [r.life 1 == 14, controls r "Serra Angel" == 1, controls r "Bear Cub" 1 == 1],
  p "Kitsune's Technique" { hand := ["Kitsune's Technique"] } (nextMain ++ [.cast "Kitsune's Technique", .pick ["player 1"]])
    fun r => [libSize r 1 == 9, (r.game.player 1).graveyard.length == 10],
  p "Kitsune's Technique, sneaking" { field := ["Bear Cub"], hand := ["Kitsune's Technique"] } (sneakIn "Kitsune's Technique")
    fun r => [libSize r 1 == 10, libSize r == 20, tappedLands r == 2],
  p "Krang, Master Mind" { field := ["Goldvein Pick", "Fishing Pole", "Leyline Axe"], hand := ["Krang, Master Mind", "Stab"] } [.cast "Krang, Master Mind"]
    fun r => [tappedLands r == 5, r.handSize 0 == 4, r.pt "Krang, Master Mind" == some (4, 4)],
  p "Krang, Master Mind, with a full hand" { hand := ["Krang, Master Mind", "Stab", "Stab", "Stab", "Stab"] } [.cast "Krang, Master Mind"]
    fun r => [tappedLands r == 8, r.handSize 0 == 4, r.pt "Krang, Master Mind" == some (1, 4)],
  p "Metalhead" { hand := ["Metalhead"], theirs := ["Serra Angel"], field := ["Goldvein Pick"] } [.cast "Metalhead", .pick ["Serra Angel"], .resolve, .use "Metalhead"]
    fun r => [inHand r "Serra Angel" 1 == 1, r.pt "Metalhead" == some (5, 5), r.has "Metalhead" .menace, r.has "Metalhead" .haste, yard r "Goldvein Pick" == 1],
  cannot <| p "Metalhead needs another artifact" { field := ["Metalhead"] } [.use "Metalhead"] fun r => [r.pt "Metalhead" == some (4, 4)],
  p "Mind Transfer Protocol" { field := ["Goldvein Pick"], hand := ["Mind Transfer Protocol"] }
    [.cast "Mind Transfer Protocol", .pick ["Goldvein Pick"], .resolve, .attack ["Goldvein Pick"], .wait .endCombat]
    fun r => [r.life 1 == 16, r.handSize 0 == 1, r.pt "Goldvein Pick" == some (4, 5)],
  p "Mind Transfer Protocol on a creature" { hand := ["Mind Transfer Protocol"], theirs := ["Bear Cub"] } [.cast "Mind Transfer Protocol", .pick ["Bear Cub"]]
    fun r => [isA r "Bear Cub" .artifact, r.pt "Bear Cub" == some (4, 5), hasType r "Bear Cub" .bear],
  p "Mind Transfer Protocol wears off" { hand := ["Mind Transfer Protocol"], theirs := ["Bear Cub"] } [.cast "Mind Transfer Protocol", .pick ["Bear Cub"], .wait .upkeep]
    fun r => [!isA r "Bear Cub" .artifact, r.pt "Bear Cub" == some (2, 2)],
  -- the Gecko isn't among the targets offered, so only the player is picked
  p "Mondo Gecko" { field := ["Mondo Gecko"], hand := ["Opt"], theirHand := ["Burst Lightning"] } [.use "Mondo Gecko", .pick ["red"], .wait .main2]
    (fun r => [colorsOf r "Mondo Gecko" == [.red], r.life 0 == 18, yard r "Opt" == 1]) [.wait .main2, .cast "Burst Lightning", .no, .pick ["Mondo Gecko", "player 0"]],
  p "Mondo Gecko attacks" { field := ["Mondo Gecko", "Bear Cub", "Goldvein Pick"], theirs := ["Serra Angel"] } [.attack ["Mondo Gecko"], .wait .endCombat]
    fun r => [r.life 1 == 18, r.handSize 0 == 2],
  p "Ooze Spill" { hand := ["Ooze Spill"], theirHand := ["Bear Cub"] } (theirMain ++ [.cast "Ooze Spill", .pick ["Bear Cub"]])
    (fun r => [yard r "Bear Cub" == 1, controls r "Mutagen" == 1]) [.cast "Bear Cub"],
  p "Ray Fillet, Man Ray" { hand := ["Ray Fillet, Man Ray"] }
    [.cast "Ray Fillet, Man Ray", .resolve, .use "Mutagen", .pick ["Ray Fillet, Man Ray"], .resolve, .use "Ray Fillet, Man Ray"]
    fun r => [r.pt "Ray Fillet, Man Ray" == some (3, 3), r.handSize 0 == 1, tappedLands r == 7],
  p "Ray Fillet and somebody else's counter" { field := ["Ray Fillet, Man Ray", "Bear Cub"] } [.use "Ray Fillet, Man Ray"]
    (fun r => [r.pt "Bear Cub" == some (3, 3), r.handSize 0 == 1]) (fix := withCounters "Bear Cub" .p1p1 2),
  p "Ray Fillet and other counters" { field := ["Ray Fillet, Man Ray", "Bear Cub"] } [.use "Ray Fillet, Man Ray"]
    (fun r => [r.handSize 0 == 0, tappedLands r == 0, r.counters "Bear Cub" (.named "charge") == 2]) (fix := withCounters "Bear Cub" (.named "charge") 2),
  p "Renet, Temporal Apprentice" { field := ["Savannah Lions"], hand := ["Renet, Temporal Apprentice", "Bear Cub", "Forest"], theirs := ["Serra Angel"], theirHand := ["Resolute Reinforcements"] }
    [.play "Forest", .cast "Bear Cub", .resolve, .wait .main2, .cast "Renet, Temporal Apprentice"]
    (fun r => [inHand r "Bear Cub" == 1, landCount r == 16, onField r "Savannah Lions" == 1, onField r "Serra Angel" == 1, onField r "Soldier" == 0, inHand r "Resolute Reinforcements" 1 == 1,
      onField r "Renet, Temporal Apprentice" == 1]) [.cast "Resolute Reinforcements"],
  p "Retro-Mutation" { field := ["Bear Cub"], hand := ["Retro-Mutation"], theirs := ["Serra Angel"] } [.cast "Retro-Mutation", .pick ["Serra Angel"]]
    fun r => [r.pt "Serra Angel" == some (0, 1), hasType r "Serra Angel" .turtle, !hasType r "Serra Angel" .angel, !r.has "Serra Angel" .flying, !canAttack r "Serra Angel", canBlock r "Serra Angel" "Bear Cub"],
  p "Return to the Sewers" { hand := ["Return to the Sewers"], theirs := ["Serra Angel"] } [.cast "Return to the Sewers", .pick ["Serra Angel"]]
    (fun r => [onTop r 1 1 == ["Serra Angel"], controls r "Mutagen" == 1]) [.pick ["top"]],
  p "Return to the Sewers, to the bottom" { hand := ["Return to the Sewers"], theirs := ["Serra Angel"] } [.cast "Return to the Sewers", .pick ["Serra Angel"]]
    (fun r => [onTop r 1 1 == ["Wastes"], inLibrary r "Serra Angel" == 1]) [.pick ["bottom"]],
  p "Sewer-veillance Cam" { hand := ["Sewer-veillance Cam"], theirs := ["Serra Angel"] } [.cast "Sewer-veillance Cam", .pick ["Serra Angel"], .yes, .pick ["tap"]]
    fun r => [r.tapped "Serra Angel"],
  p "Sewer-veillance Cam leaves" { field := ["Sewer-veillance Cam", "Bear Cub"] }
    [.attack ["Bear Cub"], .wait .main2, .use "Sewer-veillance Cam", .pick ["Bear Cub"], .yes, .pick ["untap"]]
    fun r => [!r.tapped "Bear Cub", r.handSize 0 == 2, yard r "Sewer-veillance Cam" == 1, r.life 1 == 18],
  p "Stockman, Mad Fly-entist" { hand := ["Stockman, Mad Fly-entist", "Stab"] } [.cast "Stockman, Mad Fly-entist", .pick ["Stab"]]
    fun r => [yard r "Stab" == 1, r.handSize 0 == 1, r.has "Stockman, Mad Fly-entist" .flying],
  p "Stockman, islandcycling" { hand := ["Stockman, Mad Fly-entist"], library := ["Opt", "Plains", "Island"] } [.use "Stockman, Mad Fly-entist", .pick ["Island"]]
    fun r => [inHand r "Island" == 1, r.handSize 0 == 1],
  p "Turtles in Time" { field := ["Bear Cub"], hand := ["Turtles in Time", "Stab"], yard := ["Opt"], theirs := ["Serra Angel"], theirHand := ["Swab Goblin"], theirYard := ["Unsummon"] }
    [.cast "Turtles in Time", .yes] (fun r => [r.handSize 0 == 7, libSize r == 16, (r.game.player 0).graveyard.isEmpty, exiled r "Turtles in Time" == 1, r.handSize 1 == 2, yard r "Unsummon" == 1]) [.no],
  p "Turtles in Time, the other way round" { hand := ["Turtles in Time", "Stab"], theirs := ["Serra Angel"], theirHand := ["Swab Goblin"], theirYard := ["Unsummon"] }
    [.cast "Turtles in Time", .no] (fun r => [r.handSize 0 == 1, r.handSize 1 == 7, libSize r 1 == 16, yard r "Unsummon" == 0]) [.yes],
  p "Utrom Scientists" { hand := ["Utrom Scientists"], theirs := ["Serra Angel"] } [.cast "Utrom Scientists", .pick ["Serra Angel"], .wait .endStep, .wait .draw]
    fun r => [r.tapped "Serra Angel", r.counters "Serra Angel" .stun == 0],
  p "Utrom Scientists tap nobody" { hand := ["Utrom Scientists"], theirs := ["Serra Angel"] } [.cast "Utrom Scientists", .pick []]
    fun r => [!r.tapped "Serra Angel", onField r "Utrom Scientists" == 1] ]

private def blueRulings : List Test := [
  p "Ruling: Does Machines keeps abilities" { field := ["Does Machines", "Hedron Archive"] }
    [.use "Does Machines", .resolve, .use "Does Machines", .pick ["Hedron Archive"], .wait .main2, .use "Hedron Archive"]
    fun r => [yard r "Hedron Archive" == 1, r.handSize 0 == 2],
  p "Ruling: Does Machines and a crewed Vehicle" { field := ["Does Machines", "Turtle Blimp", "Bear Cub"] }
    [.use "Does Machines", .resolve, .use "Does Machines", .pick ["Turtle Blimp"], .wait .main2, .use "Turtle Blimp", .pick ["Bear Cub"]]
    fun r => [r.pt "Turtle Blimp" == some (3, 3), r.has "Turtle Blimp" .flying],
  p "Ruling: Donatello makes Equipment fall off" { field := ["Donatello, Mutant Mechanic", "Goldvein Pick", "Bear Cub"] }
    [.use "Goldvein Pick", .pick ["Bear Cub"], .resolve, .use "Donatello, Mutant Mechanic", .pick ["Goldvein Pick"]]
    fun r => [r.pt "Bear Cub" == some (2, 2), r.pt "Goldvein Pick" == some (3, 3)],
  p "Ruling: a copied artifact enters as well" { field := ["Donatello, Gadget Master", "Mouser Foundry"] }
    [.attack ["Donatello, Gadget Master"], .pick ["Mouser Foundry"], .wait .endCombat]
    fun r => [onField r "Mouser Foundry" == 2, onField r "Robot" == 1],
  p "Ruling: a copy of a changed artifact" { field := ["Donatello, Gadget Master", "Goldvein Pick"], hand := ["Mind Transfer Protocol"] }
    [.cast "Mind Transfer Protocol", .pick ["Goldvein Pick"], .resolve, .attack ["Donatello, Gadget Master"], .pick ["Goldvein Pick"], .wait .endCombat]
    fun r => [(r.named .battlefield "Goldvein Pick").countP (fun o => (r.game.env.chars o).isCreature) == 1, onField r "Goldvein Pick" == 2],
  p "Ruling: Donatello's artifact is gone" { field := ["Goldvein Pick"], hand := ["Donatello, Turtle Techie"], theirHand := ["Disenchant"] }
    [.cast "Donatello, Turtle Techie"] (fun r => [r.handSize 0 == 0, yard r "Goldvein Pick" == 1])
    [.once "Donatello, Turtle Techie", .cast "Disenchant", .pick ["Goldvein Pick"]],
  p "Ruling: Fugitive Droid and one of several targets" { field := ["Fugitive Droid", "Bear Cub"], theirs := ["Savannah Lions"], theirHand := ["Appeal to Eirdu"] }
    [.use "Fugitive Droid", .pick ["Appeal to Eirdu"]]
    (fun r => [r.pt "Bear Cub" == some (2, 2), r.pt "Savannah Lions" == some (2, 1), yard r "Appeal to Eirdu" == 1])
    [.cast "Appeal to Eirdu", .pick ["Savannah Lions", "Bear Cub"]],
  -- BUG Ruling: Fugitive Droid when the target has left
  -- p "Ruling: Fugitive Droid when the target has left" { field := ["Fugitive Droid", "Bear Cub"], hand := ["Unsummon"], theirs := ["Savannah Lions"], theirHand := ["Appeal to Eirdu"] }
  --   [.use "Fugitive Droid", .pick ["Appeal to Eirdu"], .cast "Unsummon", .pick ["Bear Cub"]] (fun r => [r.pt "Savannah Lions" == some (4, 2), yard r "Fugitive Droid" == 1])
  --   [.cast "Appeal to Eirdu", .pick ["Savannah Lions", "Bear Cub"]],
  p "Ruling: Kitsune's target leaves" { field := ["Bear Cub"], hand := ["Kitsune, Dragon's Daughter"], theirs := ["Serra Angel"], theirHand := ["Unsummon"] }
    [.cast "Kitsune, Dragon's Daughter", .pick ["Bear Cub"], .pick ["Serra Angel"], .yes] (fun r => [inHand r "Bear Cub" == 1, controls r "Serra Angel" 1 == 1])
    [.once "Kitsune, Dragon's Daughter", .cast "Unsummon", .pick ["Bear Cub"]],
  p "Ruling: Kitsune and Auras" { field := ["Bear Cub"], hand := ["Pacifism", "Kitsune, Dragon's Daughter"], theirs := ["Serra Angel"] }
    [.cast "Pacifism", .pick ["Serra Angel"], .resolve, .cast "Kitsune, Dragon's Daughter", .pick ["Bear Cub"], .pick ["Serra Angel"], .yes]
    fun r => [controls r "Serra Angel" == 1, controls r "Pacifism" == 1, !canAttack r "Serra Angel"],
  p "Ruling: Mind Transfer Protocol and other changes" { field := ["Bear Cub"], hand := ["Giant Growth", "Mind Transfer Protocol"] }
    [.cast "Giant Growth", .pick ["Bear Cub"], .resolve, .cast "Mind Transfer Protocol", .pick ["Bear Cub"]] (fun r => [r.pt "Bear Cub" == some (8, 9)])
    (fix := withCounters "Bear Cub" .p1p1 1),
  p "Ruling: Mind Transfer Protocol after Retro-Mutation" { field := ["Bear Cub"], hand := ["Retro-Mutation", "Mind Transfer Protocol"] }
    [.cast "Retro-Mutation", .pick ["Bear Cub"], .resolve, .cast "Mind Transfer Protocol", .pick ["Bear Cub"]]
    fun r => [r.pt "Bear Cub" == some (4, 5), hasType r "Bear Cub" .turtle],
  p "Ruling: Retro-Mutation after Mind Transfer Protocol" { field := ["Bear Cub"], hand := ["Retro-Mutation", "Mind Transfer Protocol"] }
    [.cast "Mind Transfer Protocol", .pick ["Bear Cub"], .resolve, .cast "Retro-Mutation", .pick ["Bear Cub"]]
    fun r => [r.pt "Bear Cub" == some (0, 1), isA r "Bear Cub" .artifact],
  p "Ruling: Mondo Gecko, two colors" { field := ["Mondo Gecko", "Bear Cub"], hand := ["Opt", "Opt"], theirHand := ["Burst Lightning", "Stab"] }
    [.use "Mondo Gecko", .pick ["red"], .resolve, .use "Mondo Gecko", .pick ["black"], .wait .main2]
    (fun r => [colorsOf r "Mondo Gecko" == [.black], r.life 0 == 18, yard r "Bear Cub" == 1, onField r "Mondo Gecko" == 1])
    [.wait .main2, .cast "Burst Lightning", .no, .pick ["Mondo Gecko", "player 0"], .resolve, .cast "Stab", .pick ["Mondo Gecko", "Bear Cub"]],
  p "Ruling: Turtles in Time without any cards" { hand := ["Turtles in Time"] } [.cast "Turtles in Time", .yes] (fun r => [r.handSize 0 == 7, r.handSize 1 == 7]) [.yes] ]

def blue : List Test := blue1 ++ blue2 ++ blueRulings

end MTG.Test.TMT
