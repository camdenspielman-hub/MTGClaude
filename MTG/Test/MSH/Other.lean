import MTG.Test.MSH.Common

/-! # Scenarios for Marvel Super Heroes: colorless cards and lands -/

namespace MTG.Test.MSH
open MTG.Cards

private def artifacts1 : List Test := [
  p "A.I.M. Synthoids" { hand := ["A.I.M. Synthoids"], library := ["Opt", "Forest"] } [.cast "A.I.M. Synthoids", .pick ["Opt"]] fun r => [yard r "Opt" == 1, onTop r 1 == ["Forest"], r.pt "A.I.M. Synthoids" == some (1, 3)],
  p "Arc Reactor" { field := ["Goldvein Pick", "Futurist Forge"], hand := ["Arc Reactor"] } [.cast "Arc Reactor", .pick ["Goldvein Pick", "Futurist Forge"]] fun r => [r.tapped "Arc Reactor", tappedLands r == 3, r.tapped "Goldvein Pick"],
  p "Arc Reactor, mana" { field := ["Arc Reactor"], hand := ["Ultron Drone"], noLands := true } [.cast "Ultron Drone"] fun r => [onField r "Ultron Drone" == 1, r.tapped "Arc Reactor"],
  p "Captain America's Shield" { field := ["Captain America's Shield", "Bear Cub"], theirs := ["Serra Angel"] } [.use "Captain America's Shield", .pick ["Bear Cub"], .attack ["Bear Cub"], .pick ["Serra Angel"], .wait .endCombat]
    fun r => [r.pt "Bear Cub" == some (2, 10), !r.tapped "Bear Cub", r.tapped "Serra Angel", r.life 1 == 18, r.has "Captain America's Shield" .indestructible],
  p "Cosmic Cube" { field := ["Cosmic Cube", "Fire Elemental"], library := ["Opt", "Serra Angel", "Forest", "Savage Land Dinosaur", "Stab", "Island", "Bear Cub"] } [.attack ["Fire Elemental"], .pick ["Serra Angel"], .wait .endCombat]
    fun r => [onField r "Serra Angel" == 1, r.life 1 == 15, onTop r 1 == ["Bear Cub"], inLibrary r "Opt" == 1, tappedLands r == 0],
  p "Cosmic Cube, too small an attacker" { field := ["Cosmic Cube", "Bear Cub"], library := ["Serra Angel"] } [.attack ["Bear Cub"], .wait .endCombat] fun r => [onField r "Serra Angel" == 0, inLibrary r "Serra Angel" == 1],
  p "Cosmic Cube, ward" { field := ["Cosmic Cube"], theirHand := ["Disenchant"] } [.wait .endStep] (fun r => [onField r "Cosmic Cube" == 1]) [.cast "Disenchant", .pick ["Cosmic Cube"], .no],
  p "Dependable Quinjet" { field := ["Dependable Quinjet", "Fire Elemental"] } [.use "Dependable Quinjet", .pick ["Fire Elemental"], .attack ["Dependable Quinjet"], .wait .endCombat] fun r => [r.life 1 == 17, r.has "Dependable Quinjet" .flying],
  p "Dependable Quinjet, mana" { field := ["Dependable Quinjet"], hand := ["Llanowar Elves"], noLands := true } [.cast "Llanowar Elves"] fun r => [onField r "Llanowar Elves" == 1],
  p "Dependable Quinjet, too small a crew" { field := ["Dependable Quinjet", "Bear Cub"] } [.use "Dependable Quinjet", .pick ["Bear Cub"]] fun r => [!isType r "Dependable Quinjet" .creature],
  p "H.E.R.B.I.E. Scout Unit" { hand := ["H.E.R.B.I.E. Scout Unit", "Opt"], library := ["Forest"] } [.cast "H.E.R.B.I.E. Scout Unit", .pick ["Forest"]] fun r => [landCount r == 16, tappedLands r == 5, r.handSize 0 == 1, r.has "H.E.R.B.I.E. Scout Unit" .flying],
  p "Iron Man Armor" { field := ["Bear Cub"], hand := ["Iron Man Armor"] } [.cast "Iron Man Armor", .pick ["Bear Cub"]] fun r => [r.pt "Bear Cub" == some (4, 3), r.has "Bear Cub" .flying],
  p "Iron Man Armor by itself" { field := ["Iron Man Armor", "Goldvein Pick"] } [.use "Iron Man Armor" 0, .resolve, .attack ["Iron Man Armor"], .wait .endCombat] fun r => [r.life 1 == 18, r.pt "Iron Man Armor" == some (2, 2), hasType r "Iron Man Armor" .hero],
  p "S.H.I.E.L.D. Helicarrier" { field := ["Savage Land Dinosaur"], hand := ["S.H.I.E.L.D. Helicarrier"] } [.cast "S.H.I.E.L.D. Helicarrier", .resolve, .use "S.H.I.E.L.D. Helicarrier", .pick ["Savage Land Dinosaur"]]
    fun r => [onField r "Soldier" == 2, isType r "S.H.I.E.L.D. Helicarrier" .creature, r.pt "S.H.I.E.L.D. Helicarrier" == some (4, 5), r.has "S.H.I.E.L.D. Helicarrier" .flying],
  p "Super-Adaptoid" { field := ["Kid Loki"], hand := ["Super-Adaptoid"], theirs := ["Serra Angel"] } [.cast "Super-Adaptoid", .pick ["Serra Angel"]]
    fun r => [r.pt "Super-Adaptoid" == some (2, 2), r.has "Super-Adaptoid" .flying, r.has "Super-Adaptoid" .vigilance, !r.has "Super-Adaptoid" .haste],
  p "Super-Adaptoid attacks" { field := ["Super-Adaptoid", "Black Widow, Double Agent"] } [.attack ["Super-Adaptoid", "Black Widow, Double Agent"], .pick ["Black Widow, Double Agent"], .wait .endCombat] (fun r => [r.has "Super-Adaptoid" .deathtouch, r.counters "Super-Adaptoid" (.keyword .deathtouch) == 1, r.life 1 == 15]),
  p "The Ten Rings" { field := ["The Ten Rings"], hand := List.replicate 3 "Forest" } [.wait .endStep, .wait .upkeep] fun r => [r.handSize 0 == 10],
  p "The Ten Rings and more cards" { field := ["The Ten Rings"], hand := List.replicate 12 "Forest" } [.wait .endStep, .wait .upkeep] fun r => [r.handSize 0 == 10, yard r "Forest" == 2],
  p "Ultron, Artificial Malevolence" { field := ["Ultron, Artificial Malevolence"], hand := ["Goldvein Pick"] } [.cast "Goldvein Pick", .yes] fun r => [onField r "Goldvein Pick" == 2, r.pt "Goldvein Pick" == none || pts r "Goldvein Pick" == [(2, 2)], tappedLands r == 4],
  p "Ultron and an artifact creature" { field := ["Ultron, Artificial Malevolence"], hand := ["Aerial Doombot"] } [.cast "Aerial Doombot", .yes] fun r => [pts r "Aerial Doombot" == [(1, 1), (1, 1)]],
  p "Ultron, not paid" { field := ["Ultron, Artificial Malevolence"], hand := ["Aerial Doombot"] } [.cast "Aerial Doombot", .no] fun r => [onField r "Aerial Doombot" == 1],
  p "Ultron Drone" { hand := ["Ultron Drone"] } [.cast "Ultron Drone", .resolve, .use "Ultron Drone"] fun r => [r.pt "Ultron Drone" == some (4, 5), r.pt "Robot Villain" == some (2, 2), tappedLands r == 6],
  p "Vibranium Energy Daggers" { field := ["Vibranium Energy Daggers", "Bear Cub"], hand := ["Disenchant"] } [.use "Vibranium Energy Daggers", .pick ["Bear Cub"], .resolve, .cast "Disenchant", .pick ["Vibranium Energy Daggers"]]
    fun r => [r.pt "Bear Cub" == some (4, 4), tappedLands r == 5],
  p "The Vision" { field := ["The Vision"], hand := ["Opt", "Think Twice", "Burst Lightning"] } [.cast "Opt", .pick ["mode 2"], .resolve, .resolve, .cast "Think Twice", .pick ["mode 0"], .resolve, .resolve, .cast "Burst Lightning", .no, .pick ["player 1"], .pick ["mode 1"]] fun r => [r.handSize 0 == 3, r.has "The Vision" .doubleStrike, r.has "The Vision" .indestructible, r.has "The Vision" .vigilance],
  p "Viv Vision, Teen Synthezoid" { hand := ["Viv Vision, Teen Synthezoid"] } ([.cast "Viv Vision, Teen Synthezoid", .resolve, .use "Viv Vision, Teen Synthezoid"] ++ nextMain ++ [.attack ["Viv Vision, Teen Synthezoid"], .wait .endCombat]) fun r => [r.life 1 == 16, r.handSize 0 == 2],
  p "Viv Vision, too weak" { field := ["Viv Vision, Teen Synthezoid"] } [.attack ["Viv Vision, Teen Synthezoid"], .wait .endCombat] fun r => [r.life 1 == 18, r.handSize 0 == 0, r.has "Viv Vision, Teen Synthezoid" .flying]]

/-- A creature spell that costs one mana of this color. -/
private def one : Color → String
  | .white => "Savannah Lions" | .blue => "Aerial Doombot" | .black => "Pulse Tracker" | .red => "Stark Industries Executive" | .green => "Llanowar Elves"

/-- A land that enters tapped, gains 1 life and makes two colors. -/
private def gains (n : String) (a b : Color) : List Test := [
  p s!"{n} enters" { hand := [n] } [.play n] fun r => [r.life 0 == 21, r.tapped n],
  p s!"{n}, mana" { field := [n, n], hand := [one a, one b], noLands := true } [.cast (one a), .resolve, .cast (one b)] fun r => [onField r (one a) == 1, onField r (one b) == 1]]

/-- A land whose colors depend on a basic land or on this turn. -/
private def fast (n : String) (a b : Color) : List Test := [
  p s!"{n} on the turn it enters" { hand := [n, one a], noLands := true } [.play n, .cast (one a)] fun r => [onField r (one a) == 1],
  p s!"{n} with a basic land" { field := [n, if b == .green then "Plains" else "Forest"], hand := [one b], noLands := true } [.cast (one b)] fun r => [onField r (one b) == 1],
  p s!"{n} alone" { field := [n, n], hand := [one a], noLands := true } [.cast (one a)] fun r => [onField r (one a) == 0],
  p s!"{n}, colorless mana" { field := [n, n], hand := ["A.I.M. Synthoids"], noLands := true } [.cast "A.I.M. Synthoids"] fun r => [onField r "A.I.M. Synthoids" == 1]]

private def lands1 : List Test :=
  gains "A.I.M. Labs" .blue .black ++ gains "Asgardian Citadel" .red .white ++ gains "Avengers Hangar" .white .blue ++
  gains "Birnin Zana Plaza" .green .white ++ gains "Fisk Tower" .white .black ++ gains "Hell's Kitchen" .black .red ++
  gains "Los Diablos Missile Base" .red .green ++ gains "Pym Technologies" .green .blue ++ gains "Stark Industries" .blue .red ++
  gains "Subterranean Cavern" .black .green ++
  fast "Dark Fortress" .black .red ++ fast "Gathering Place" .green .white ++ fast "Gleaming Bastion" .white .blue ++
  fast "Hidden Lair" .blue .black ++ fast "Training Compound" .red .green

private def lands2 : List Test := [
  p "Avengers Tower" { field := ["Avengers Tower"], hand := ["Quicksilver, Brash Blur"], noLands := true } [.cast "Quicksilver, Brash Blur"] fun r => [onField r "Quicksilver, Brash Blur" == 1],
  p "Avengers Tower and another spell" { field := ["Avengers Tower"], hand := ["Stark Industries Executive"], noLands := true } [.cast "Stark Industries Executive"] fun r => [r.handSize 0 == 1],
  p "Avengers Tower digs" { field := ["Avengers Tower"], library := ["Opt", "Speed, Young Avenger", "Forest", "Island"] } [.use "Avengers Tower", .pick ["Speed, Young Avenger"]] fun r => [inHand r "Speed, Young Avenger" == 1, onTop r 1 == ["Island"], tappedLands r == 5],
  p "Baxter Building, four mana" { field := ["Baxter Building", "Mountain", "Mountain", "Mountain", "Mountain"], noLands := true } [.resolve] fun r => [filtersMana r "Baxter Building"],
  p "Baxter Building draws" { field := ["Baxter Building", "Aegis Turtle"] } [.use "Baxter Building"] fun r => [r.handSize 0 == 1, tappedLands r == 5],
  never <| p "Baxter Building and small creatures" { field := ["Baxter Building", "Bear Cub"] } [.use "Baxter Building"] fun r => [!r.tapped "Baxter Building", r.handSize 0 == 1],
  p "Castle Doom" { field := ["Castle Doom", "Goldvein Pick"] } [.use "Castle Doom"] fun r => [r.pt "Doombot" == some (3, 3), yard r "Goldvein Pick" == 1, tappedLands r == 4],
  p "Castle Doom, mana" { field := ["Castle Doom"], hand := ["Aerial Doombot"], noLands := true } [.cast "Aerial Doombot"] fun r => [onField r "Aerial Doombot" == 1],
  p "Castle Doom and another spell" { field := ["Castle Doom"], hand := ["Llanowar Elves"], noLands := true } [.cast "Llanowar Elves"] fun r => [r.handSize 0 == 1],
  p "Surveillance Room" { hand := ["Surveillance Room"], library := ["Opt"] } [.play "Surveillance Room", .pick ["Opt"]] fun r => [yard r "Opt" == 1, !r.tapped "Surveillance Room"],
  p "Surveillance Room, mana" { field := ["Surveillance Room", "Mountain"], hand := ["A.I.M. Synthoids"], noLands := true } [.cast "A.I.M. Synthoids"] fun r => [onField r "A.I.M. Synthoids" == 1],
  p "Surveillance Room filters mana" { field := ["Surveillance Room", "Mountain"], noLands := true } [.resolve] fun r => [filtersMana r "Surveillance Room"],
  p "Villainous Hideout" { field := ["Villainous Hideout", "Agents of HYDRA"], library := ["Opt"] } [.use "Villainous Hideout", .pick ["Agents of HYDRA"]] fun r => [r.pt "Agents of HYDRA" == some (2, 2), yard r "Opt" == 1, tappedLands r == 4],
  p "Villainous Hideout, mana" { field := ["Villainous Hideout"], hand := ["Aerial Doombot"], noLands := true } [.cast "Aerial Doombot"] fun r => [onField r "Aerial Doombot" == 1],
  p "Villainous Hideout and another spell" { field := ["Villainous Hideout"], hand := ["Llanowar Elves"], noLands := true } [.cast "Llanowar Elves"] fun r => [r.handSize 0 == 1],
  p "Plains, Island, Swamp, Mountain and Forest" { field := ["Plains", "Island", "Swamp", "Mountain"], hand := ["Forest", "Savannah Lions", "Aerial Doombot", "Pulse Tracker", "Stark Industries Executive", "Llanowar Elves"], noLands := true }
    [.play "Forest", .cast "Savannah Lions", .resolve, .cast "Aerial Doombot", .resolve, .cast "Pulse Tracker", .resolve, .cast "Stark Industries Executive", .resolve, .cast "Llanowar Elves"] fun r => [r.handSize 0 == 0, tappedLands r == 5]]

/-- Awkward cases.  There are no published rulings for this set, so these follow from the rules named. -/
private def rulings : List Test := [
  p "Ruling: a second legendary Equipment" { field := ["Ultron, Artificial Malevolence"], hand := ["Captain America's Shield"] } [.cast "Captain America's Shield", .yes, .wait .beginCombat] fun r => [onField r "Captain America's Shield" == 1, tappedLands r == 4], -- 704.5j
  p "Ruling: The Ten Rings and ten cards" { field := ["The Ten Rings"], hand := List.replicate 10 "Forest", library := ["Opt"] } [.wait .endStep, .wait .upkeep] fun r => [r.handSize 0 == 10, onTop r 1 == ["Opt"]], -- 603.4
  p "Ruling: Cosmic Cube and the front face" { field := ["Cosmic Cube", "Fire Elemental"], library := ["King T'Challa"] } [.attack ["Fire Elemental"], .pick ["King T'Challa"], .wait .endCombat] fun r => [onField r "King T'Challa" == 1, r.life 1 == 15], -- 712.8c
  p "Ruling: Cosmic Cube and the back face" { field := ["Cosmic Cube", "Savage Land Dinosaur"], library := ["King T'Challa"] } [.attack ["Savage Land Dinosaur"], .pick ["King T'Challa"], .pick ["Black Panther, Hope Enduring"], .wait .endCombat] -- 712.8b
    fun r => [onField r "Black Panther, Hope Enduring" == 1, tappedLands r == 0],
  p "Ruling: an Equipment that becomes a creature falls off" { field := ["Iron Man Armor", "Bear Cub"] } [.use "Iron Man Armor" 1, .pick ["Bear Cub"], .resolve, .use "Iron Man Armor" 0] fun r => [r.pt "Bear Cub" == some (2, 2), r.pt "Iron Man Armor" == some (1, 1)], -- 301.5c
  p "Ruling: The Vision has no mode left" { field := ["The Vision"], hand := ["Opt", "Burst Lightning", "Burst Lightning", "Burst Lightning"] } -- 700.2, 603.3c
    [.cast "Opt", .pick ["mode 2"], .resolve, .cast "Burst Lightning", .no, .pick ["player 1"], .pick ["mode 0"], .resolve, .cast "Burst Lightning", .no, .pick ["player 1"], .pick ["mode 1"], .resolve, .cast "Burst Lightning", .no, .pick ["player 1"]]
    fun r => [r.life 1 == 14, r.handSize 0 == 2],
  -- 608.2h
  p "Ruling: Viv Vision grows in time" { field := ["Viv Vision, Teen Synthezoid"], hand := ["Giant Growth"] } [.attack ["Viv Vision, Teen Synthezoid"], .cast "Giant Growth", .pick ["Viv Vision, Teen Synthezoid"], .wait .endCombat] fun r => [r.handSize 0 == 1, r.life 1 == 15]]

def other : List Test := artifacts1 ++ lands1 ++ lands2 ++ rulings

end MTG.Test.MSH
