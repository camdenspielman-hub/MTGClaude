import MTG.Test.TMT.Black

/-! # Scenarios for Teenage Mutant Ninja Turtles: red cards -/

namespace MTG.Test.TMT
open MTG.Cards

/-- How much mana a player has left in the pool. -/
def pool (r : Result) (p : PlayerId := 0) : Nat := (r.game.player p).mana.length

private def red1 : List Test := [
  p "Bot Bashing Time" { hand := ["Bot Bashing Time"], theirs := ["Serra Angel"] } [.cast "Bot Bashing Time", .pick ["Serra Angel"]]
    fun r => [exiled r "Serra Angel" == 1],
  p "Bot Bashing Time only lasts a turn" { hand := ["Bot Bashing Time", "Hero's Downfall"], theirs := ["Groundchuck & Dirtbag"] }
    ([.cast "Bot Bashing Time", .pick ["Groundchuck & Dirtbag"]] ++ theirMain ++ [.cast "Hero's Downfall", .pick ["Groundchuck & Dirtbag"]])
    fun r => [yard r "Groundchuck & Dirtbag" == 1],
  p "Broadcast Takeover" { field := ["Buzz Bots"], hand := ["Broadcast Takeover"], theirs := ["Crustacean Commando", "Mechanized Ninja Cavalry", "Goldvein Pick"] }
    [.cast "Broadcast Takeover", .resolve, .use "Goldvein Pick", .pick ["Mechanized Ninja Cavalry"], .resolve, .attack ["Mechanized Ninja Cavalry"], .wait .endCombat]
    (fun r => [r.life 1 == 18, controls r "Goldvein Pick" == 1, controls r "Crustacean Commando" 1 == 1]) (fix := tappedAtFirst "Mechanized Ninja Cavalry"),
  p "Broadcast Takeover ends" { hand := ["Broadcast Takeover"], theirs := ["Goldvein Pick"] } [.cast "Broadcast Takeover", .wait .upkeep]
    fun r => [controls r "Goldvein Pick" 1 == 1],
  p "Casey Jones, Jury-Rig Justiciar" { hand := ["Casey Jones, Jury-Rig Justiciar"], library := ["Opt", "Goldvein Pick", "Bear Cub", "Stab", "Unsummon"] }
    [.cast "Casey Jones, Jury-Rig Justiciar", .pick ["Goldvein Pick"]]
    fun r => [inHand r "Goldvein Pick" == 1, onTop r 1 == ["Unsummon"], r.handSize 0 == 1, canAttack r "Casey Jones, Jury-Rig Justiciar"],
  p "Casey Jones, Jury-Rig Justiciar, declines" { hand := ["Casey Jones, Jury-Rig Justiciar"], library := ["Goldvein Pick"] }
    [.cast "Casey Jones, Jury-Rig Justiciar", .pick []] fun r => [r.handSize 0 == 0, inLibrary r "Goldvein Pick" == 1],
  p "Casey Jones, Vigilante" { hand := ["Casey Jones, Vigilante"] } [.cast "Casey Jones, Vigilante"] fun r => [r.handSize 0 == 3],
  p "Casey Jones, Vigilante, later" { hand := ["Casey Jones, Vigilante"] } ([.cast "Casey Jones, Vigilante"] ++ nextMain)
    fun r => [r.handSize 0 == 1, (r.game.player 0).graveyard.length == 3],
  p "Casey Jones, Vigilante, only once" { hand := ["Casey Jones, Vigilante"] } ([.cast "Casey Jones, Vigilante"] ++ nextMain ++ nextMain) fun r => [r.handSize 0 == 2],
  p "Cool but Rude" { field := ["Cool but Rude", "Bear Cub"], hand := ["Stab"] } [.attack ["Bear Cub"], .yes, .wait .endCombat]
    fun r => [yard r "Stab" == 1, r.handSize 0 == 1, r.life 1 == 18],
  p "Cool but Rude keeps the card" { field := ["Cool but Rude", "Bear Cub"], hand := ["Stab"] } [.attack ["Bear Cub"], .no, .wait .endCombat]
    fun r => [inHand r "Stab" == 1, r.handSize 0 == 1],
  p "Cool but Rude, level 2" { field := ["Cool but Rude", "Bear Cub"], hand := ["Stab"] } [.use "Cool but Rude", .resolve, .attack ["Bear Cub"], .yes, .wait .endCombat]
    fun r => [r.handSize 0 == 1, r.life 1 == 16],
  p "Cool but Rude, level 3" { field := ["Cool but Rude"], hand := ["Stab"], library := ["Opt", "Unsummon"] }
    [.use "Cool but Rude", .resolve, .use "Cool but Rude", .pick ["Unsummon"]]
    fun r => [r.handSize 0 == 1, inLibrary r "Unsummon" == 0, (r.game.player 0).graveyard.length == 1, r.life 1 == 18],
  p "General Traag, Heart of Stone" { field := ["Goldvein Pick"], hand := ["General Traag, Heart of Stone"], theirs := ["Serra Angel"] }
    [.cast "General Traag, Heart of Stone", .yes, .pick ["Serra Angel"]]
    fun r => [yard r "Goldvein Pick" == 1, yard r "Serra Angel" == 1],
  p "General Traag keeps the artifact" { field := ["Goldvein Pick"], hand := ["General Traag, Heart of Stone"], theirs := ["Serra Angel"] }
    [.cast "General Traag, Heart of Stone", .no] fun r => [onField r "Goldvein Pick" == 1, onField r "Serra Angel" == 1],
  p "General Traag, alone" { hand := ["General Traag, Heart of Stone"], theirs := ["Serra Angel", "Goldvein Pick"] } [.cast "General Traag, Heart of Stone"]
    fun r => [onField r "General Traag, Heart of Stone" == 1, onField r "Serra Angel" == 1],
  p "Hard-Won Jitte" { field := ["Hard-Won Jitte", "Bear Cub"] } [.use "Hard-Won Jitte", .pick ["Bear Cub"], .resolve, .attack ["Bear Cub"], .wait .endCombat]
    fun r => [r.life 1 == 16, tappedLands r == 2],
  p "Improvised Arsenal" { field := ["Improvised Arsenal", "Goldvein Pick", "Buzz Bots", "Bear Cub"], theirs := ["Goldvein Pick"] }
    [.use "Improvised Arsenal" 1, .pick ["Bear Cub"]] fun r => [r.pt "Bear Cub" == some (5, 2), tappedLands r == 1],
  p "Improvised Arsenal, twice" { field := ["Improvised Arsenal", "Bear Cub"] } [.use "Improvised Arsenal", .resolve, .use "Improvised Arsenal" 1, .pick ["Bear Cub"]]
    fun r => [onField r "Improvised Arsenal" == 2, r.pt "Bear Cub" == some (4, 2)],
  p "Jennika's Technique" { field := ["Bear Cub"], hand := ["Jennika's Technique"], theirs := ["Savannah Lions", "Serra Angel"] } [.cast "Jennika's Technique"]
    fun r => [yard r "Bear Cub" == 1, yard r "Savannah Lions" == 1, onField r "Serra Angel" == 1, tappedLands r == 3],
  p "Jennika's Technique, sneaking" { field := ["Bear Cub"], hand := ["Jennika's Technique"], theirs := ["Savannah Lions", "Serra Angel"] }
    (sneakIn "Jennika's Technique")
    fun r => [inHand r "Bear Cub" == 1, yard r "Savannah Lions" == 1, onField r "Serra Angel" == 1, tappedLands r == 1, r.life 1 == 20],
  p "Manhole Missile" { hand := ["Manhole Missile", "Stab"], theirs := ["Bear Cub"] } [.cast "Manhole Missile", .pick ["Bear Cub"], .yes]
    fun r => [yard r "Bear Cub" == 1, inLibrary r "Stab" == 1, onTop r 1 == ["Wastes"], r.handSize 0 == 1],
  p "Manhole Missile keeps the card" { hand := ["Manhole Missile", "Stab"], theirs := ["Bear Cub"] } [.cast "Manhole Missile", .pick ["Bear Cub"], .no]
    fun r => [inHand r "Stab" == 1, r.handSize 0 == 1],
  p "Manhole Missile, last card" { hand := ["Manhole Missile"], theirs := ["Bear Cub"] } [.cast "Manhole Missile", .pick ["Bear Cub"]]
    fun r => [yard r "Bear Cub" == 1, r.handSize 0 == 0],
  p "Mouser Attack!" { hand := ["Mouser Attack!"] } [.cast "Mouser Attack!", .pick ["mode 0"]]
    fun r => [r.pt "Robot" == some (1, 1), isA r "Robot" .artifact, colorsOf r "Robot" == []],
  p "Mouser Attack!, the other mode" { field := ["Bear Cub"], hand := ["Mouser Attack!"] } [.cast "Mouser Attack!", .pick ["mode 1"], .pick ["Bear Cub"]]
    fun r => [r.pt "Bear Cub" == some (5, 2), r.has "Bear Cub" .firstStrike, onField r "Robot" == 0],
  p "Mouser Foundry" { hand := ["Mouser Foundry"], theirs := ["Bear Cub"] } [.cast "Mouser Foundry", .resolve, .use "Mouser Foundry", .pick ["Bear Cub"]]
    fun r => [onField r "Robot" == 2, yard r "Bear Cub" == 1, yard r "Mouser Foundry" == 1],
  p "Mutant Town Musicians" { field := ["Mutant Town Musicians"], hand := ["Bear Cub"], theirHand := ["Savannah Lions"] } [.cast "Bear Cub"]
    fun r => [r.pt "Mutant Town Musicians" == some (3, 4), r.has "Mutant Town Musicians" .trample] ]

private def red2 : List Test := [
  p "Null Group Biological Assets" { field := ["Null Group Biological Assets"], hand := ["Stab"], theirs := ["Bear Cub"] }
    [.attack ["Null Group Biological Assets"], .yes, .wait .main2]
    (fun r => [yard r "Bear Cub" == 1, onField r "Null Group Biological Assets" == 1, yard r "Stab" == 1, r.handSize 0 == 1])
    [.block [("Bear Cub", "Null Group Biological Assets")]],
  p "Null Group Biological Assets in the other turn" { field := ["Null Group Biological Assets"], theirs := ["Bear Cub"] }
    [.block [("Null Group Biological Assets", "Bear Cub")], .wait .endCombat]
    (fun r => [yard r "Bear Cub" == 1, yard r "Null Group Biological Assets" == 1]) [.attack ["Bear Cub"]],
  p "Old Hob, Alleycat Blues" { field := ["Old Hob, Alleycat Blues"] } [.attack ["Mutant"], .wait .endCombat] fun r => [r.life 1 == 18, r.pt "Mutant" == some (2, 2)],
  p "Old Hob's Mutant at the end" { field := ["Old Hob, Alleycat Blues"] } [.attack ["Mutant"], .wait .upkeep] fun r => [r.life 1 == 18, onField r "Mutant" == 0],
  p "Old Hob saves the Mutant" { field := ["Old Hob, Alleycat Blues"] }
    [.attack ["Mutant"], .wait .declareAttackers, .use "Old Hob, Alleycat Blues", .pick ["Mutant"], .wait .upkeep] fun r => [r.life 1 == 18, onField r "Mutant" == 1],
  cannot <| p "Old Hob needs an attacking token" { field := ["Old Hob, Alleycat Blues", "Bear Cub"] }
    [.attack ["Bear Cub"], .wait .declareAttackers, .use "Old Hob, Alleycat Blues"] fun r => [onField r "Bear Cub" == 1],
  p "Purple Dragon Punks" { field := ["Purple Dragon Punks"], hand := ["Skateboard"], noLands := true } [.cast "Skateboard", .pick ["Purple Dragon Punks"]]
    fun r => [onField r "Skateboard" == 1, r.tapped "Purple Dragon Punks"],
  p "Purple Dragon Punks and abilities" { field := ["Purple Dragon Punks", "Skateboard", "Bear Cub"], noLands := true } [.use "Skateboard", .pick ["Bear Cub"]]
    fun r => [r.pt "Bear Cub" == some (3, 2), r.tapped "Purple Dragon Punks"],
  p "Purple Dragon Punks and other spells" { field := ["Purple Dragon Punks"], hand := ["Burst Lightning"], noLands := true } [.cast "Burst Lightning"]
    fun r => [inHand r "Burst Lightning" == 1, r.life 1 == 20, !r.tapped "Purple Dragon Punks"],
  p "Raphael, Most Attitude" { field := ["Raphael, Most Attitude"], hand := ["Bear Cub"], library := ["Opt"] }
    [.cast "Bear Cub", .yes, .resolve, .attack ["Raphael, Most Attitude"], .wait .main2, .cast "Opt"]
    fun r => [yard r "Opt" == 1, r.life 1 == 16, r.has "Raphael, Most Attitude" .menace],
  p "Raphael, Most Attitude, and a land" { field := ["Raphael, Most Attitude"], hand := ["Bear Cub"], library := ["Forest"] }
    [.cast "Bear Cub", .yes, .resolve, .attack ["Raphael, Most Attitude"], .wait .main2, .play "Forest"] fun r => [landCount r == 16],
  cannot <| p "Raphael, Most Attitude, without an attack" { field := ["Raphael, Most Attitude"], hand := ["Bear Cub"], library := ["Opt"] }
    [.cast "Bear Cub", .yes, .resolve, .cast "Opt"] fun r => [exiled r "Opt" == 1],
  cannot <| p "Raphael, Most Attitude, only one card" { field := ["Raphael, Most Attitude"], hand := ["Bear Cub", "Savannah Lions"], library := ["Opt", "Unsummon"] }
    [.cast "Bear Cub", .yes, .resolve, .cast "Savannah Lions", .yes, .resolve, .attack ["Raphael, Most Attitude"], .wait .main2, .cast "Opt", .resolve, .cast "Unsummon", .pick ["Bear Cub"]]
    fun r => [yard r "Opt" == 1, exiled r "Unsummon" == 1],
  p "Raphael, Most Attitude, leaves the card" { field := ["Raphael, Most Attitude"], hand := ["Bear Cub"], library := ["Opt"] } [.cast "Bear Cub", .no]
    fun r => [onTop r 1 == ["Opt"]],
  p "Raphael, Ninja Destroyer" { field := ["Raphael, Ninja Destroyer"], theirs := ["Bear Cub"] } [.attack ["Raphael, Ninja Destroyer"], .wait .main2]
    fun r => [r.life 1 == 20, yard r "Bear Cub" == 1, pool r == 2, (r.game.player 0).mana.all (·.type == .color .red)],
  p "Raphael, Ninja Destroyer, a turn later" { field := ["Raphael, Ninja Destroyer"], theirs := ["Bear Cub"] } [.attack ["Raphael, Ninja Destroyer"], .wait .upkeep]
    fun r => [yard r "Bear Cub" == 1, pool r == 0],
  p "Raphael, the Nightwatcher" { field := ["Raphael, the Nightwatcher", "Bear Cub", "Savannah Lions"] }
    [.attack ["Raphael, the Nightwatcher", "Bear Cub"], .wait .endCombat] fun r => [r.life 1 == 12, !r.has "Savannah Lions" .doubleStrike],
  p "Raphael, the Nightwatcher, sneaking" { field := ["Bear Cub", "Savannah Lions"], hand := ["Raphael, the Nightwatcher"] }
    [.attack ["Bear Cub", "Savannah Lions"], .wait .declareBlockers, .cast "Raphael, the Nightwatcher" 1, .pick ["Bear Cub"], .wait .endCombat]
    fun r => [r.life 1 == 12, tappedLands r == 3],
  p "Raphael, Tough Turtle" { field := ["Raphael, Tough Turtle"], hand := ["Bear Cub"], theirHand := ["Savannah Lions"] } ([.cast "Bear Cub"] ++ theirMain)
    (fun r => [r.life 1 == 19, controls r "Savannah Lions" 1 == 1]) [.cast "Savannah Lions"],
  p "Raphael's Technique" { hand := ["Raphael's Technique", "Stab"], theirHand := ["Opt"] } [.cast "Raphael's Technique", .yes]
    (fun r => [yard r "Stab" == 1, r.handSize 0 == 7, inHand r "Opt" 1 == 1, r.handSize 1 == 1]) [.no],
  p "Raphael's Technique, sneaking" { field := ["Bear Cub"], hand := ["Raphael's Technique"], theirHand := ["Opt"] } (sneakIn "Raphael's Technique" ++ [.no])
    (fun r => [r.handSize 0 == 1, yard r "Opt" == 1, r.handSize 1 == 7, tappedLands r == 3]) [.yes],
  p "Ravenous Robots" { field := ["Ravenous Robots"], hand := ["Goldvein Pick", "Stab"] } [.cast "Goldvein Pick", .resolve, .use "Ravenous Robots"]
    fun r => [onField r "Robot" == 1, canAttack r "Robot", r.tapped "Ravenous Robots"],
  p "Ravenous Robots isn't cast under itself" { field := ["Bear Cub"], hand := ["Ravenous Robots", "Unsummon"] }
    [.cast "Ravenous Robots", .resolve, .cast "Unsummon", .pick ["Bear Cub"]] fun r => [onField r "Robot" == 0],
  p "Rock Soldiers" { hand := ["Rock Soldiers"], theirs := ["Goldvein Pick", "Buzz Bots"] } [.cast "Rock Soldiers", .pick ["Goldvein Pick"]]
    fun r => [yard r "Goldvein Pick" == 1, onField r "Buzz Bots" == 1],
  p "Rock Soldiers and artifact creatures" { hand := ["Rock Soldiers"], theirs := ["Buzz Bots"] } [.cast "Rock Soldiers"]
    fun r => [onField r "Buzz Bots" == 1, onField r "Rock Soldiers" == 1],
  p "Slash, Reptile Rampager" { field := ["Slash, Reptile Rampager"], hand := ["Bear Cub"] } [.cast "Bear Cub"] fun r => [r.life 1 == 18],
  p "Slash attacks" { field := ["Slash, Reptile Rampager"] } [.attack ["Slash, Reptile Rampager"], .wait .endCombat]
    fun r => [r.life 1 == 11, r.pt "Mutant" == some (2, 2)],
  p "Spicy Oatmeal Pizza" { hand := ["Spicy Oatmeal Pizza"], theirs := ["Serra Angel"] } [.cast "Spicy Oatmeal Pizza", .pick ["Serra Angel"]]
    fun r => [yard r "Serra Angel" == 1, r.life 0 == 17],
  p "Spicy Oatmeal Pizza for yourself" { hand := ["Spicy Oatmeal Pizza"] } [.cast "Spicy Oatmeal Pizza", .pick ["player 0"], .resolve, .use "Spicy Oatmeal Pizza"]
    fun r => [r.life 0 == 16, yard r "Spicy Oatmeal Pizza" == 1],
  p "Wingnut, Bat on the Belfry" { field := ["Wingnut, Bat on the Belfry"], hand := ["Bear Cub"] } [.cast "Bear Cub", .pick ["flying"]]
    fun r => [r.has "Wingnut, Bat on the Belfry" .flying, !r.has "Wingnut, Bat on the Belfry" .menace, !r.has "Wingnut, Bat on the Belfry" .haste],
  p "Wingnut, menace" { field := ["Wingnut, Bat on the Belfry"], hand := ["Bear Cub"] } [.cast "Bear Cub", .pick ["menace or haste"], .pick ["menace"]]
    fun r => [r.has "Wingnut, Bat on the Belfry" .menace, !r.has "Wingnut, Bat on the Belfry" .flying],
  p "Wingnut, haste" { field := ["Wingnut, Bat on the Belfry"], hand := ["Bear Cub"] } [.cast "Bear Cub", .pick ["menace or haste"], .pick ["haste"]]
    fun r => [r.has "Wingnut, Bat on the Belfry" .haste, !r.has "Wingnut, Bat on the Belfry" .menace],
  p "Wingnut attacks" { field := ["Wingnut, Bat on the Belfry", "Bear Cub", "Savannah Lions"] } [.attack ["Wingnut, Bat on the Belfry", "Bear Cub"], .wait .endCombat]
    fun r => [r.life 1 == 16, r.pt "Savannah Lions" == some (2, 1), r.pt "Bear Cub" == some (3, 2), r.pt "Wingnut, Bat on the Belfry" == some (1, 2)],
  p "Zog, Triceraton Castaway" { field := ["Bear Cub"], hand := ["Zog, Triceraton Castaway"], theirs := ["Serra Angel", "Savannah Lions"] }
    [.cast "Zog, Triceraton Castaway", .pick ["Serra Angel"]]
    fun r => [!canBlock r "Serra Angel" "Bear Cub", canBlock r "Savannah Lions" "Bear Cub", r.has "Zog, Triceraton Castaway" .reach],
  p "Zog, mountaincycling" { hand := ["Zog, Triceraton Castaway"], library := ["Opt", "Mountain"] } [.use "Zog, Triceraton Castaway", .pick ["Mountain"]]
    fun r => [inHand r "Mountain" == 1, yard r "Zog, Triceraton Castaway" == 1] ]

private def redRulings : List Test := [
  p "Ruling: Bot Bashing Time and another way to die" { hand := ["Bot Bashing Time", "Stab"], theirs := ["Groundchuck & Dirtbag"] }
    [.cast "Bot Bashing Time", .pick ["Groundchuck & Dirtbag"], .resolve, .cast "Stab", .pick ["Groundchuck & Dirtbag"]] fun r => [exiled r "Groundchuck & Dirtbag" == 1],
  p "Ruling: Improvised Arsenal is gone already" { field := ["Improvised Arsenal"], theirHand := ["Disenchant"] } [.use "Improvised Arsenal"]
    (fun r => [onField r "Improvised Arsenal" == 1, yard r "Improvised Arsenal" == 1])
    [.cast "Disenchant", .pick ["Improvised Arsenal"]],
  p "Ruling: a copy of Improvised Arsenal copies itself" { field := ["Improvised Arsenal"] }
    [.use "Improvised Arsenal", .resolve, .use "Improvised Arsenal", .resolve, .use "Improvised Arsenal"] fun r => [onField r "Improvised Arsenal" == 4],
  p "Ruling: Manhole Missile without its target" { hand := ["Manhole Missile", "Stab"], theirs := ["Bear Cub"], theirHand := ["Unsummon"] }
    [.cast "Manhole Missile", .pick ["Bear Cub"], .yes]
    (fun r => [inHand r "Stab" == 1, inHand r "Bear Cub" 1 == 1]) [.cast "Unsummon", .pick ["Bear Cub"]] |> cannot,
  p "Ruling: Old Hob's Mutant isn't destroyed later" { field := ["Old Hob, Alleycat Blues"] }
    ([.attack ["Mutant"], .wait .declareAttackers, .use "Old Hob, Alleycat Blues", .pick ["Mutant"]] ++ nextMain ++ [.wait .beginCombat])
    fun r => [onField r "Mutant" == 2],
  p "Ruling: Raphael leaves and returns" { field := ["Raphael, Most Attitude"], hand := ["Bear Cub", "Go Ninja Go"], library := ["Opt"] }
    [.cast "Bear Cub", .yes, .resolve, .cast "Go Ninja Go", .pick ["mode 0"], .pick ["Raphael, Most Attitude"], .resolve, .wait .main2, .cast "Opt"]
    (fun r => [exiled r "Opt" == 1]) |> cannot,
  p "Ruling: Raphael's enrage and two blockers" { field := ["Raphael, Ninja Destroyer"], theirs := ["Bear Cub", "Savannah Lions"] }
    [.attack ["Raphael, Ninja Destroyer"], .wait .main2]
    (fun r => [pool r == 4, yard r "Raphael, Ninja Destroyer" == 1]) [.block [("Bear Cub", "Raphael, Ninja Destroyer"), ("Savannah Lions", "Raphael, Ninja Destroyer")]],
  p "Ruling: Raphael's Technique with an empty hand" { hand := ["Raphael's Technique"] } [.cast "Raphael's Technique", .yes]
    (fun r => [r.handSize 0 == 7, r.handSize 1 == 7]) [.yes],
  p "Ruling: the pizza wasn't that spicy" { hand := ["Spicy Oatmeal Pizza"], theirs := ["Serra Angel"], theirHand := ["Unsummon"] }
    [.cast "Spicy Oatmeal Pizza", .pick ["Serra Angel"]] (fun r => [r.life 0 == 20, inHand r "Serra Angel" 1 == 1])
    [.once "Spicy Oatmeal Pizza", .cast "Unsummon", .pick ["Serra Angel"]] ]

def red : List Test := red1 ++ red2 ++ redRulings

end MTG.Test.TMT
