import MTG.Test.LorwynRulings

/-! # Scenarios for Reality Fracture: red cards -/

namespace MTG.Test.FRA
open MTG.Cards

/-- There is one Jace token, with this many loyalty counters. -/
private def jaceHas (r : Result) (n : Nat) : Bool := onField r "Jace" == 1 && r.counters "Jace" .loyalty == n
private def loyal (n : String) (k : Nat) : Game → Game := withCounters n .loyalty k
private def powers (r : Result) (n : String) : List (Option Int) := (r.named .battlefield n).map fun o => (r.game.env.chars o).power
private def mine (r : Result) (n : String) : Nat := r.count .battlefield n (some 0)

private def common : List Test := [
  p "Ajani's Anguish" { field := ["Bear Cub"], hand := ["Ajani's Anguish"] } [.cast "Ajani's Anguish", .num 3, .pick ["player 1"]]
    fun r => [r.life 1 == 17, r.has "Bear Cub" .trample, tappedLands r == 4],
  p "Artifist Acumen" { field := ["Bear Cub"], hand := ["Artifist Acumen"] } [.cast "Artifist Acumen"]
    fun r => [r.has "Bear Cub" .firstStrike, r.handSize 0 == 1],
  p "Awaken the Inferno" { field := ["Bear Cub"], hand := ["Awaken the Inferno"], theirs := ["Serra Angel"] }
    [.cast "Awaken the Inferno", .pick ["Serra Angel"], .pick ["Bear Cub"]] fun r => [yard r "Serra Angel" == 1, r.pt "Bear Cub" == some (3, 3)],
  p "Awaken the Inferno, one target" { field := ["Bear Cub"], hand := ["Awaken the Inferno"], theirs := ["Serra Angel"] }
    [.cast "Awaken the Inferno", .pick ["Serra Angel"], .pick []] fun r => [yard r "Serra Angel" == 1, r.pt "Bear Cub" == some (2, 2)],
  p "Awaken the Inferno, cycled" { hand := ["Awaken the Inferno"], library := ["Opt", "Mountain"] } [.use "Awaken the Inferno", .pick ["Mountain"]]
    fun r => [inHand r "Mountain" == 1, yard r "Awaken the Inferno" == 1, tappedLands r == 2],
  p "Chandra's Emberling" { field := ["Chandra's Emberling"], hand := ["Opt", "Bear Cub"] } [.cast "Opt", .resolve, .cast "Bear Cub"]
    fun r => [r.pt "Chandra's Emberling" == some (3, 3), r.has "Chandra's Emberling" .haste],
  p "Command the Stage" { hand := ["Heartstring Puller", "Command the Stage"] } [.cast "Heartstring Puller", .resolve, .cast "Command the Stage"]
    fun r => [powers r "Cadet" == [some 3, some 2], r.pt "Heartstring Puller" == some (3, 1)],
  p "Command the Stage comes back" { hand := ["Cast Away Doubt"], yard := ["Command the Stage"] } [.cast "Cast Away Doubt", .resolve, .wait .upkeep, .wait .draw]
    fun r => [inHand r "Command the Stage" == 1, r.game.turn == 6],
  p "Command the Stage after combat damage" { field := ["Bear Cub"], yard := ["Command the Stage"] } [.attack ["Bear Cub"], .wait .upkeep, .wait .draw]
    fun r => [yard r "Command the Stage" == 1, r.life 1 == 18],
  p "Craterclaw Colossus" { field := ["Bear Cub", "Feldon's Cane"], hand := ["Craterclaw Colossus"] } [.cast "Craterclaw Colossus"]
    fun r => [r.pt "Craterclaw Colossus" == some (7, 5), r.pt "Bear Cub" == some (4, 2), r.has "Bear Cub" .trample, r.has "Craterclaw Colossus" .haste],
  p "Curse-Marred Demon" { hand := ["Curse-Marred Demon"], library := ["Stab", "Opt"] } [.cast "Curse-Marred Demon", .pick ["Opt"]]
    fun r => [yard r "Opt" == 1, r.handSize 0 == 0, inLibrary r "Stab" == 1, r.has "Curse-Marred Demon" .flying, r.has "Curse-Marred Demon" .trample],
  p "Curse-Marred Demon and other cards" { hand := ["Curse-Marred Demon", "Forest", "Forest"], library := ["Opt"] } [.cast "Curse-Marred Demon", .pick ["Opt"]]
    fun r => [r.handSize 0 == 2, (r.game.player 0).graveyard.length == 1],
  p "Draconic Visitor" { field := ["Draconic Visitor"], hand := ["Rapacious Dragon", "Dragon Fodder"] } [.cast "Rapacious Dragon", .resolve, .cast "Dragon Fodder"]
    fun r => [onField r "Dragon" == 2, r.pt "Dragon" == some (5, 5), r.has "Dragon" .flying, onField r "Treasure" == 0, onField r "Goblin" == 2,
      r.has "Draconic Visitor" .flying],
  p "Eardrum Rattler" { field := ["Eardrum Rattler", "Bear Cub"], theirs := ["Serra Angel"] } [.use "Eardrum Rattler", .pick ["Bear Cub"]]
    fun r => [!canBlock r "Serra Angel" "Bear Cub", canBlock r "Serra Angel" "Eardrum Rattler", r.tapped "Eardrum Rattler"],
  { p "Eardrum Rattler and a strong creature" { field := ["Eardrum Rattler", "Serra Angel"] } [.use "Eardrum Rattler"]
      fun r => [!r.tapped "Eardrum Rattler"] with unfinished := true },
  p "Essence Burn" { hand := ["Essence Burn"], theirs := ["Bear Cub", "Serra Angel"] } [.cast "Essence Burn", .pick ["Bear Cub"]]
    fun r => [exiled r "Bear Cub" == 1, yard r "Bear Cub" == 0],
  { p "Essence Burn needs black or green" { hand := ["Essence Burn"], theirs := ["Serra Angel"] } [.cast "Essence Burn"]
      fun r => [onField r "Serra Angel" == 1] with unfinished := true },
  p "Face Yourself" { hand := ["Face Yourself"], theirs := ["Serra Angel", "Bear Cub"] }
    [.cast "Face Yourself", .pick ["player 1"], .resolve, .attack ["Serra Angel", "Bear Cub"], .wait .endCombat]
    fun r => [mine r "Serra Angel" == 1, mine r "Bear Cub" == 1, r.life 1 == 14],
  p "Face Yourself ends" { hand := ["Face Yourself"], theirs := ["Serra Angel"] } [.cast "Face Yourself", .pick ["player 1"], .resolve, .wait .endStep, .wait .upkeep]
    fun r => [mine r "Serra Angel" == 0, onField r "Serra Angel" == 1],
  p "Face Yourself with a planeswalker" { field := ["Ajani Resolute"], hand := ["Face Yourself"], theirs := ["Serra Angel"] }
    [.cast "Face Yourself", .pick ["player 1"], .resolve, .wait .endStep, .wait .upkeep] (fun r => [mine r "Serra Angel" == 1]) (fix := loyal "Ajani Resolute" 2),
  p "Fulminous Forte hits everything" { field := ["Savannah Lions"], hand := ["Fulminous Forte"], theirs := ["Savannah Lions", "Bear Cub", "Ajani Resolute"] }
    [.cast "Fulminous Forte", .pick ["mode 0"]]
    (fun r => [r.count .battlefield "Savannah Lions" (some 0) == 1, yard r "Savannah Lions" == 1, damageOn r "Bear Cub" == [1], r.counters "Ajani Resolute" .loyalty == 1])
    (fix := loyal "Ajani Resolute" 2),
  p "Fulminous Forte hits one" { hand := ["Fulminous Forte"], theirs := ["Serra Angel"] } [.cast "Fulminous Forte", .pick ["mode 1"], .pick ["Serra Angel"]]
    fun r => [yard r "Serra Angel" == 1]]

private def uncommon : List Test := [
  p "Hallway Heckler and Vicious Verse" { hand := ["Hallway Heckler"] } [.cast "Hallway Heckler", .resolve, .cast "Vicious Verse", .pick ["player 1"]]
    fun r => [r.life 1 == 19, tappedLands r == 4],
  p "Hallway Heckler" { field := ["Hallway Heckler"], hand := ["Opt"], library := ["Stab"] } [.use "Hallway Heckler", .pick ["Opt"]]
    fun r => [yard r "Opt" == 1, inHand r "Stab" == 1],
  p "Heartstring Puller" { hand := ["Heartstring Puller"] } [.cast "Heartstring Puller"] fun r => [r.pt "Cadet" == some (2, 2), r.has "Heartstring Puller" .trample],
  p "Identity Echo" { field := ["Identity Echo", "Bear Cub"], library := ["Opt", "Forest", "Serra Angel", "Stab"] } [.use "Identity Echo", .pick ["Bear Cub"]]
    fun r => [exiled r "Bear Cub" == 1, onField r "Serra Angel" == 1, onTop r 1 == ["Stab"], inLibrary r "Opt" == 1, inLibrary r "Forest" == 1],
  p "Identity Echo at another time" { field := ["Identity Echo", "Bear Cub"] } [.wait .beginCombat, .use "Identity Echo", .pick ["Bear Cub"]]
    fun r => [r.game.turn == 5, r.game.step == .main2, exiled r "Bear Cub" == 1],
  p "Master of Barbs" { field := ["Master of Barbs", "Bear Cub"], hand := ["Cast Away Doubt"], theirs := ["Swab Goblin"] } [.cast "Cast Away Doubt"]
    fun r => [r.pt "Master of Barbs" == some (3, 1), r.pt "Bear Cub" == some (3, 2), r.pt "Swab Goblin" == some (2, 2), r.has "Master of Barbs" .menace],
  p "Master of Barbs and combat damage" { field := ["Master of Barbs"] } [.attack ["Master of Barbs"], .wait .endCombat]
    fun r => [r.life 1 == 18, r.pt "Master of Barbs" == some (2, 1)],
  p "No Admittance" { hand := ["No Admittance"], theirs := ["Bear Cub"] } [.cast "No Admittance", .pick ["Bear Cub"]] fun r => [yard r "Bear Cub" == 1, jaceHas r 1],
  p "Pompous Battlemage and Improvised Act" { hand := ["Pompous Battlemage", "Stab"], library := ["Opt"] }
    [.cast "Pompous Battlemage", .resolve, .cast "Improvised Act", .yes]
    fun r => [yard r "Stab" == 1, inHand r "Opt" == 1, r.pt "Pompous Battlemage" == some (2, 2)],
  p "Improvised Act without discarding" { hand := ["Pompous Battlemage", "Stab"], library := ["Opt"] }
    [.cast "Pompous Battlemage", .resolve, .cast "Improvised Act", .no] fun r => [inHand r "Stab" == 1, inHand r "Opt" == 0],
  p "Pyre Rhymer and Molten Tide" { field := only ["Mountain"] 6, hand := ["Pyre Rhymer", "Swab Goblin"], noLands := true }
    [.cast "Pyre Rhymer", .resolve, .cast "Molten Tide", .resolve, .cast "Swab Goblin"]
    fun r => [onField r "Swab Goblin" == 1, tappedLands r == 5, r.pt "Pyre Rhymer" == some (4, 4)],
  p "Skilled Battlecarver" { field := ["Skilled Battlecarver"] } [.use "Skilled Battlecarver"]
    fun r => [r.has "Skilled Battlecarver" .firstStrike, r.pt "Skilled Battlecarver" == some (3, 1)],
  p "Skilled Battlecarver on the other player's turn" { field := ["Skilled Battlecarver"] } [.wait .upkeep] fun r => [!r.has "Skilled Battlecarver" .firstStrike],
  p "Stingcaster Mage" { hand := ["Stingcaster Mage"], yard := ["Opt", "Bear Cub"] } [.cast "Stingcaster Mage", .pick ["Opt"], .resolve, .cast "Opt"]
    fun r => [exiled r "Opt" == 1, r.handSize 0 == 1, tappedLands r == 3, r.has "Stingcaster Mage" .haste],
  p "Tether Technician" { hand := ["Tether Technician", "Opt"], theirs := ["Bear Cub"] } [.cast "Tether Technician", .yes, .pick ["Bear Cub"]]
    fun r => [yard r "Opt" == 1, yard r "Bear Cub" == 1, r.has "Tether Technician" .reach],
  p "Tether Technician, nothing discarded" { hand := ["Tether Technician", "Opt"], theirs := ["Bear Cub"] } [.cast "Tether Technician", .no]
    fun r => [inHand r "Opt" == 1, onField r "Bear Cub" == 1],
  p "Violent Echoes" { hand := ["Violent Echoes"], theirs := ["Serra Angel"] } [.cast "Violent Echoes", .pick ["Serra Angel"]]
    fun r => [yard r "Serra Angel" == 1, jaceHas r 2],
  p "Violent Echoes, exactly enough" { hand := ["Violent Echoes"], theirs := ["Herald of Eternal Dawn"] } [.cast "Violent Echoes", .pick ["Herald of Eternal Dawn"]]
    fun r => [yard r "Herald of Eternal Dawn" == 1, onField r "Jace" == 0],
  p "Wrath of the Bloodmane" { hand := ["Wrath of the Bloodmane"], theirs := ["Serra Angel"] } [.cast "Wrath of the Bloodmane", .pick ["Serra Angel"]]
    fun r => [yard r "Serra Angel" == 1, tappedLands r == 3],
  p "Wrath of the Bloodmane with a legend" { field := ["Giada, Font of Hope"], hand := ["Wrath of the Bloodmane"], theirs := ["Bear Cub"] }
    [.cast "Wrath of the Bloodmane", .pick ["Bear Cub"]] fun r => [yard r "Bear Cub" == 1, tappedLands r == 2]]

private def legends : List Test := [
  p "Ajani Unrelenting, +1" { field := ["Ajani Unrelenting", "Bear Cub"] } [.use "Ajani Unrelenting" 0]
    (fun r => [r.pt "Bear Cub" == some (3, 2), r.has "Bear Cub" .haste, r.pt "Cadet" == some (3, 2), r.has "Cadet" .haste]) (fix := loyal "Ajani Unrelenting" 5),
  p "Ajani Unrelenting, −2" { field := ["Ajani Unrelenting", "Bear Cub"], hand := ["Opt", "Stab", "Opt"] } [.use "Ajani Unrelenting" 1]
    (fun r => [yard r "Opt" == 2, yard r "Stab" == 1, r.handSize 0 == 2]) (fix := loyal "Ajani Unrelenting" 5),
  p "Ajani Unrelenting, −3" { field := ["Ajani Unrelenting", "Bear Cub"], theirs := ["Serra Angel"] } [.use "Ajani Unrelenting" 2]
    (fun r => [yard r "Bear Cub" == 1, yard r "Serra Angel" == 1, onField r "Cadet" == 1]) (fix := loyal "Ajani Unrelenting" 5),
  p "Arni, Renowned Champion" { field := ["Arni, Renowned Champion"], hand := ["Bear Cub"], theirHand := ["Spectral Sailor"] } [.cast "Bear Cub"]
    (fun r => [r.pt "Arni, Renowned Champion" == some (3, 5), r.has "Arni, Renowned Champion" .trample]) [.cast "Spectral Sailor"],
  p "Chandra, Torch of Defiance casts" { field := ["Chandra, Torch of Defiance"], library := ["Bear Cub"] } [.use "Chandra, Torch of Defiance" 0, .pick ["Bear Cub"]]
    (fun r => [onField r "Bear Cub" == 1, r.life 1 == 20, tappedLands r == 2]) (fix := loyal "Chandra, Torch of Defiance" 4),
  p "Chandra, Torch of Defiance burns" { field := ["Chandra, Torch of Defiance"], library := ["Bear Cub"] } [.use "Chandra, Torch of Defiance" 0, .pick []]
    (fun r => [exiled r "Bear Cub" == 1, r.life 1 == 18]) (fix := loyal "Chandra, Torch of Defiance" 4),
  p "Chandra, Torch of Defiance and a land" { field := ["Chandra, Torch of Defiance"], library := ["Forest"] } [.use "Chandra, Torch of Defiance" 0]
    (fun r => [exiled r "Forest" == 1, r.life 1 == 18, r.asked.isEmpty]) (fix := loyal "Chandra, Torch of Defiance" 4),
  p "Chandra, Torch of Defiance makes mana" { field := ["Chandra, Torch of Defiance"], hand := ["Swab Goblin"], noLands := true }
    [.use "Chandra, Torch of Defiance" 1, .resolve, .cast "Swab Goblin"] (fun r => [onField r "Swab Goblin" == 1]) (fix := loyal "Chandra, Torch of Defiance" 4),
  p "Chandra, Torch of Defiance, −3" { field := ["Chandra, Torch of Defiance"], theirs := ["Serra Angel"] } [.use "Chandra, Torch of Defiance" 2, .pick ["Serra Angel"]]
    (fun r => [yard r "Serra Angel" == 1, r.counters "Chandra, Torch of Defiance" .loyalty == 1]) (fix := loyal "Chandra, Torch of Defiance" 4),
  p "Chandra, Torch of Defiance, −7" { field := ["Chandra, Torch of Defiance"], hand := ["Opt"] }
    [.use "Chandra, Torch of Defiance" 2, .resolve, .cast "Opt", .pick ["player 1"]] (fun r => [r.life 1 == 15]) (fix := loyal "Chandra, Torch of Defiance" 7),
  p "Gallia, the Merrymaker" { field := ["Gallia, the Merrymaker", "Bear Cub", "Savannah Lions"] } []
    (fun r => [r.has "Gallia, the Merrymaker" .haste, r.has "Bear Cub" .haste, !r.has "Savannah Lions" .haste]) (fix := withCounters "Bear Cub" .p1p1 1),
  p "Gallia, the Merrymaker gives a counter" { field := ["Gallia, the Merrymaker", "Savannah Lions"], hand := ["Bear Cub"] }
    [.cast "Bear Cub", .resolve, .use "Gallia, the Merrymaker", .pick ["Bear Cub"]] fun r => [r.pt "Bear Cub" == some (3, 3), r.has "Bear Cub" .haste],
  { p "Gallia, the Merrymaker and older creatures" { field := ["Gallia, the Merrymaker", "Savannah Lions"] } [.use "Gallia, the Merrymaker"]
      fun r => [!r.tapped "Gallia, the Merrymaker"] with unfinished := true },
  p "Jiang Yanggu, Alone" { field := ["Jiang Yanggu, Alone", "Bear Cub"], hand := ["Opt", "Stab"] } [.attack ["Bear Cub"], .pick ["Opt"], .wait .endCombat]
    fun r => [yard r "Opt" == 1, r.handSize 0 == 2, r.pt "Bear Cub" == some (3, 3), r.life 1 == 17, r.has "Jiang Yanggu, Alone" .menace],
  p "Jiang Yanggu, Alone counts earlier discards" { field := ["Jiang Yanggu, Alone", "Bear Cub", "Hallway Heckler"], hand := ["Opt", "Stab"] }
    [.use "Hallway Heckler", .pick ["Opt"], .resolve, .attack ["Bear Cub"], .pick ["Stab"], .wait .endCombat] fun r => [r.pt "Bear Cub" == some (4, 4)],
  p "Jiang Yanggu, not alone" { field := ["Jiang Yanggu, Alone", "Bear Cub"], hand := ["Opt"] } [.attack ["Bear Cub", "Jiang Yanggu, Alone"], .wait .endCombat]
    fun r => [inHand r "Opt" == 1, r.life 1 == 14],
  p "Kiora of Fire and Ashes" { hand := ["Kiora of Fire and Ashes"] } [.cast "Kiora of Fire and Ashes", .resolve, .use "Kiora of Fire and Ashes"]
    fun r => [onField r "Dragon" == 2, r.pt "Dragon" == some (5, 5), r.has "Dragon" .flying],
  p "Koth, the Geomancer and a Mountain" { field := ["Koth, the Geomancer"], hand := ["Mountain", "Swab Goblin"], noLands := true }
    [.play "Mountain", .resolve, .cast "Swab Goblin"] fun r => [onField r "Swab Goblin" == 1, r.life 1 == 19, r.has "Koth, the Geomancer" .reach],
  p "Koth, the Geomancer and a Forest" { field := ["Koth, the Geomancer"], hand := ["Forest", "Bear Cub"], noLands := true }
    [.play "Forest", .resolve, .cast "Bear Cub", .wait .main2] fun r => [inHand r "Bear Cub" == 1, r.life 1 == 19],
  p "Marwyn, the Clearcutter" { field := ["Marwyn, the Clearcutter"] } [.use "Marwyn, the Clearcutter", .pick ["Forest"]]
    fun r => [yard r "Forest" == 1, r.handSize 0 == 1, r.tapped "Marwyn, the Clearcutter"],
  p "Pia, Determined Rebuilder" { field := ["Bear Cub", "Feldon's Cane"], hand := ["Pia, Determined Rebuilder"] }
    [.cast "Pia, Determined Rebuilder", .resolve, .use "Pia, Determined Rebuilder", .pick ["Bear Cub"]]
    fun r => [r.pt "Thopter" == some (1, 1), r.has "Thopter" .flying, r.pt "Bear Cub" == some (4, 2)],
  p "Samut, Hazoret's Champion" { hand := ["Samut, Hazoret's Champion", "Savannah Lions"] }
    [.cast "Samut, Hazoret's Champion", .resolve, .cast "Savannah Lions", .resolve, .attack ["Samut, Hazoret's Champion", "Savannah Lions"], .wait .endCombat]
    fun r => [r.life 1 == 16],
  p "Tetsuko Umezawa, Pursuer" { field := ["Tetsuko Umezawa, Pursuer", "Bear Cub"], hand := ["Opt"], theirs := ["Savannah Lions", "Serra Angel"] }
    [.cast "Opt", .resolve, .attack ["Tetsuko Umezawa, Pursuer", "Bear Cub"], .wait .endCombat]
    (fun r => [r.life 1 == 19, r.pt "Tetsuko Umezawa, Pursuer" == some (3, 5), r.has "Tetsuko Umezawa, Pursuer" .doubleStrike])
    [.block [("Savannah Lions", "Tetsuko Umezawa, Pursuer"), ("Serra Angel", "Bear Cub")]],
  p "Tomik, Izzet Sparkmage" { field := ["Tomik, Izzet Sparkmage"], hand := ["Cast Away Doubt"] }
    [.attack ["Tomik, Izzet Sparkmage"], .wait .main2, .cast "Cast Away Doubt"]
    fun r => [r.life 1 == 16, r.life 0 == 18, r.pt "Tomik, Izzet Sparkmage" == some (2, 3)],
  p "Tomik, Izzet Sparkmage and their creature" { field := ["Tomik, Izzet Sparkmage"], hand := ["No Admittance"], theirs := ["Serra Angel"] }
    [.cast "No Admittance", .pick ["Serra Angel"]] fun r => [yard r "Serra Angel" == 1],
  p "Way of the Pyromancer" { field := ["Mountain", "Mountain"], hand := ["Way of the Pyromancer", "Crash Through"], noLands := true }
    [.cast "Way of the Pyromancer", .resolve, .use "Jace" 1, .resolve, .cast "Crash Through"] fun r => [jaceHas r 3, yard r "Crash Through" == 1, r.handSize 0 == 1],
  p "Way of the Warlord" { hand := ["Way of the Warlord"], theirs := ["Bear Cub"] }
    [.cast "Way of the Warlord", .resolve, .use "Jace" 2, .pick ["Bear Cub"], .pick ["player 1"]]
    fun r => [jaceHas r 1, yard r "Bear Cub" == 1, r.life 1 == 18],
  p "Way of the Warlord with a player only" { hand := ["Way of the Warlord"], theirs := ["Bear Cub"] }
    [.cast "Way of the Warlord", .resolve, .use "Jace" 2, .pick [], .pick ["player 1"]] fun r => [onField r "Bear Cub" == 1, r.life 1 == 18],
  p "Winter, Team Player" { field := ["Mountain", "Mountain", "Bear Cub", "Savannah Lions", "Goblin Smuggler"], hand := ["Winter, Team Player"], noLands := true }
    [.cast "Winter, Team Player", .pick ["Bear Cub", "Savannah Lions", "Goblin Smuggler"]] fun r => [r.pt "Winter, Team Player" == some (3, 3), r.tapped "Bear Cub", r.tapped "Savannah Lions"],
  p "Winter, Team Player and a noncreature spell" { field := ["Winter, Team Player", "Bear Cub"], hand := ["Opt"] } [.cast "Opt"]
    fun r => [r.pt "Winter, Team Player" == some (4, 3), r.pt "Bear Cub" == some (3, 2)]]

/-- What the official rulings say about these cards. -/
private def rulings : List Test := [
  -- the tokens are entirely different, but they still enter tapped
  p "Ruling: Draconic Visitor keeps tokens tapped" { field := ["Draconic Visitor"], hand := ["Tenured Tethermage"] } [.cast "Tenured Tethermage", .yes, .pick ["Swamp"]]
    fun r => [onField r "Dragon" == 2, r.tapped "Dragon", onField r "Heartwood" == 0, r.pt "Dragon" == some (5, 5)],
  -- it matters who gets the token, not whose spell makes it
  p "Ruling: Draconic Visitor and an opponent's Treasure" { hand := ["Vraska, the Cutting Glare"], theirs := ["Draconic Visitor", "Bear Cub"] }
    [.cast "Vraska, the Cutting Glare", .pick ["Bear Cub"]] fun r => [r.count .battlefield "Dragon" (some 1) == 1, onField r "Treasure" == 0],
  -- a copy of an artifact creature becomes a plain Dragon, without the haste and the sacrifice that came with the copy
  p "Ruling: Draconic Visitor and Face Yourself" { field := ["Draconic Visitor", "Keeper of the Quiet Hour"], hand := ["Face Yourself"] }
    [.cast "Face Yourself", .pick ["player 0"], .resolve, .wait .endStep, .wait .upkeep]
    fun r => [mine r "Dragon" == 1, !r.has "Dragon" .haste, mine r "Draconic Visitor" == 1, mine r "Keeper of the Quiet Hour" == 1, onField r "Jace" == 0],
  p "Ruling: Eardrum Rattler and a creature that grows first" { field := ["Eardrum Rattler", "Bear Cub"], hand := ["Giant Growth"], theirs := ["Swab Goblin"] }
    [.use "Eardrum Rattler", .pick ["Bear Cub"], .cast "Giant Growth", .pick ["Bear Cub"]] fun r => [r.pt "Bear Cub" == some (5, 5), canBlock r "Swab Goblin" "Bear Cub"],
  p "Ruling: Eardrum Rattler and a creature that grows later" { field := ["Eardrum Rattler", "Bear Cub"], hand := ["Giant Growth"], theirs := ["Swab Goblin"] }
    [.use "Eardrum Rattler", .pick ["Bear Cub"], .resolve, .cast "Giant Growth", .pick ["Bear Cub"]] fun r => [r.pt "Bear Cub" == some (5, 5), !canBlock r "Swab Goblin" "Bear Cub"],
  -- the first rabbit sees two tokens, the new one sees the bear
  p "Ruling: Face Yourself's tokens see each other" { field := ["Hinterland Sanctifier", "Bear Cub"], hand := ["Face Yourself"] } [.cast "Face Yourself", .pick ["player 0"]]
    fun r => [r.life 0 == 23, mine r "Hinterland Sanctifier" == 2],
  p "Ruling: Face Yourself takes X as 0" { hand := ["Face Yourself"], theirs := ["Guiding Hydra"] } [.cast "Face Yourself", .pick ["player 1"]]
    (fun r => [onField r "Guiding Hydra" == 1, mine r "Guiding Hydra" == 0]) (fix := withCounters "Guiding Hydra" .p1p1 3),
  p "Ruling: Face Yourself's tokens may enter prepared" { hand := ["Face Yourself"], theirs := ["Konstrari Improviser"] } [.cast "Face Yourself", .pick ["player 1"], .resolve, .cast "Soul Tether"]
    fun r => [mine r "Heartwood" == 1, tappedLands r == 10],
  p "Ruling: Face Yourself copies what a copy is" { field := ["Hall of Echoes", "Bear Cub"], hand := ["Face Yourself"] }
    [.use "Hall of Echoes", .pick ["Bear Cub"], .resolve, .cast "Face Yourself", .pick ["player 0"]] (fun r => [powers r "Bear Cub" == [some 2, some 4, some 2, some 2] || powers r "Bear Cub" == [some 4, some 2, some 2, some 2]])
    (fix := withCounters "Bear Cub" .p1p1 2),
  -- damage already there makes less of it lethal; on a planeswalker everything beyond its loyalty is too much
  p "Ruling: Violent Echoes on a damaged creature" { hand := ["No Admittance", "Violent Echoes"], theirs := ["Serra Angel"] }
    [.cast "No Admittance", .pick ["Serra Angel"], .resolve, .cast "Violent Echoes", .pick ["Serra Angel"]] fun r => [yard r "Serra Angel" == 1, jaceHas r 6],
  p "Ruling: Violent Echoes on a planeswalker" { hand := ["Violent Echoes"], theirs := ["Ajani Resolute"] } [.cast "Violent Echoes", .pick ["Ajani Resolute"]]
    (fun r => [yard r "Ajani Resolute" == 1, jaceHas r 4]) (fix := loyal "Ajani Resolute" 2),
  p "Ruling: Ajani Unrelenting's token comes before the ability" { field := ["Ajani Unrelenting"] } [.use "Ajani Unrelenting" 0, .resolve, .attack ["Cadet"], .wait .main2]
    (fun r => [r.life 1 == 17]) (fix := loyal "Ajani Unrelenting" 5),
  p "Ruling: Chandra, Torch of Defiance's emblem and a countered spell" { field := ["Chandra, Torch of Defiance"], hand := ["Opt"], theirHand := ["Countersculpt"] }
    [.use "Chandra, Torch of Defiance" 2, .resolve, .cast "Opt", .pick ["player 1"]] (fun r => [r.life 1 == 15, r.handSize 0 == 0])
    [.cast "Countersculpt", .pick ["mode 1"], .pick ["Opt"]] (loyal "Chandra, Torch of Defiance" 7),
  -- the other attacker goes for a planeswalker, so the first is alone for the player
  p "Ruling: Jiang Yanggu, Alone and an attack on a planeswalker" { field := ["Jiang Yanggu, Alone", "Bear Cub", "Savannah Lions"], hand := ["Opt"], theirs := ["Ajani Resolute"] }
    [.attack ["Bear Cub attacks player 1", "Savannah Lions attacks Ajani Resolute"], .wait .main2]
    (fun r => [r.pt "Bear Cub" == some (3, 3), r.pt "Savannah Lions" == some (2, 1), yard r "Opt" == 1, yard r "Ajani Resolute" == 1]) (fix := loyal "Ajani Resolute" 2),
  p "Ruling: Winter, Team Player and a creature that just arrived" { hand := ["Bear Cub", "Winter, Team Player"] } [.cast "Bear Cub", .resolve, .cast "Winter, Team Player", .pick ["Bear Cub"]]
    fun r => [onField r "Winter, Team Player" == 1, r.tapped "Bear Cub", tappedLands r == 6],
  -- a preparation card in a graveyard is only a creature card
  p "Ruling: Stingcaster Mage and a preparation card" { hand := ["Stingcaster Mage"], yard := ["Fatehold Chronologist"] } [.cast "Stingcaster Mage"]
    fun r => [onField r "Stingcaster Mage" == 1, r.asked.isEmpty],
  p "Ruling: Hallway Heckler is a creature spell" { hand := ["Hallway Heckler"], theirHand := ["Essence Scatter"] } [.cast "Hallway Heckler"]
    (fun r => [yard r "Hallway Heckler" == 1, r.game.exile.isEmpty]) [.cast "Essence Scatter", .pick ["Hallway Heckler"]]]

def red : List Test := common ++ uncommon ++ legends ++ rulings

end MTG.Test.FRA
