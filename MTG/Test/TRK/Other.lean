import MTG.Test.TRK.Rulings

/-! # Scenarios for Star Trek: colorless cards and lands -/

namespace MTG.Test.TRK
open MTG.Cards

private def artifacts : List Test := [
  p "Class-F Shuttlecraft" { field := ["Class-F Shuttlecraft"], hand := ["Moopsy"], noLands := true } [.cast "Moopsy"] fun r => [onField r "Moopsy" == 1, r.tapped "Class-F Shuttlecraft"],
  p "Class-F Shuttlecraft attacks" { field := ["Class-F Shuttlecraft"] } [.attack ["Class-F Shuttlecraft"], .wait .main2]
    (fun r => [r.life 1 == 18, r.has "Class-F Shuttlecraft" .flying, !r.tapped "Class-F Shuttlecraft"]) (fix := charged "Class-F Shuttlecraft" 6),
  p "Combadge" { hand := ["Combadge"] } [.cast "Combadge"] fun r => [onField r "Combadge" == 2, tappedLands r == 3],
  p "Combadge, two of them" { field := ["Combadge", "Combadge", "Bear Cub", "Savannah Lions"], theirs := ["Serra Angel"] }
    [.use "Combadge", .pick ["Bear Cub"], .resolve, .use "Combadge" 1, .pick ["Savannah Lions"], .resolve, .attack ["Bear Cub"], .wait .main2]
    fun r => [!canBlock r "Serra Angel" "Bear Cub", canBlock r "Serra Angel" "Savannah Lions", r.life 1 == 18],
  p "Combadge, only one creature" { field := ["Combadge", "Combadge", "Bear Cub", "Savannah Lions"], theirs := ["Serra Angel"] }
    [.use "Combadge", .pick ["Bear Cub"], .resolve, .use "Combadge" 1, .pick ["Bear Cub"], .resolve, .attack ["Bear Cub"], .wait .main2]
    fun r => [canBlock r "Serra Angel" "Bear Cub", r.life 1 == 18],
  p "Crystalline Entity" { field := ["Bear Cub", "Goldvein Pick"], hand := ["Crystalline Entity"], theirs := ["Serra Angel", "Diamond Mare"] } [.cast "Crystalline Entity"]
    fun r => [yard r "Bear Cub" == 1, yard r "Serra Angel" == 1, onField r "Diamond Mare" == 1, onField r "Goldvein Pick" == 1, r.pt "Crystalline Entity" == some (7, 7), r.has "Crystalline Entity" .flying],
  p "Crystalline Entity comes back" { field := ["Bear Cub"], hand := ["Zombify"], yard := ["Crystalline Entity"] } [.cast "Zombify", .pick ["Crystalline Entity"]]
    fun r => [onField r "Crystalline Entity" == 1, onField r "Bear Cub" == 1],
  p "Cybernetic Specialist" { hand := ["Cybernetic Specialist"], library := ["Opt"] } [.cast "Cybernetic Specialist", .pick ["Opt"]] fun r => [yard r "Opt" == 1],
  p "Cybernetic Specialist cleans up" { field := ["Cybernetic Specialist"], yard := ["Opt"], library := ["Stab"] } [.use "Cybernetic Specialist", .pick ["Opt"]]
    fun r => [inLibrary r "Opt" == 1, onTop r 1 == ["Stab"], tappedLands r == 1, r.tapped "Cybernetic Specialist"],
  p "Deep Space 9" { hand := ["Deep Space 9"], library := ["Bear Cub", "Opt", "Forest", "Goldvein Pick", "Stab"] } [.cast "Deep Space 9"]
    fun r => [onField r "Bear Cub" == 1, exiled r "Opt" == 1, landCount r == 16, onField r "Goldvein Pick" == 1, onTop r 1 == ["Stab"], r.pt "Bear Cub" == some (2, 2)],
  p "Deep Space 9 next turn" { field := ["Deep Space 9"], library := ["Bear Cub", "Opt", "Stab", "Goldvein Pick"] } nextUpkeep
    (fun r => [onField r "Goldvein Pick" == 1, exiled r "Stab" == 1, r.pt "Bear Cub" == some (5, 5)]) (fix := charged "Deep Space 9" 9),
  p "Engineered Explosives" { field := ["Forest", "Island", "Bajor"], hand := ["Engineered Explosives"], theirs := ["Bear Cub", "Savannah Lions", "Goldvein Pick"], noLands := true }
    ([.cast "Engineered Explosives", .num 2] ++ nextMain ++ [.use "Engineered Explosives"])
    fun r => [yard r "Bear Cub" == 1, onField r "Savannah Lions" == 1, yard r "Goldvein Pick" == 1, yard r "Engineered Explosives" == 1, landCount r == 3],
  p "Engineered Explosives with one color" { field := only ["Forest"] 3, hand := ["Engineered Explosives"], noLands := true } [.cast "Engineered Explosives", .num 3]
    fun r => [r.counters "Engineered Explosives" charge == 1],
  p "The Holodeck, graveyard" { field := ["The Holodeck"], yard := ["Bear Cub", "Forest"] } [.cast "Bear Cub"] fun r => [onField r "Bear Cub" == 1, yard r "Forest" == 1, r.game.turn == 5],
  p "The Holodeck, outside" { field := ["The Holodeck"] } [.cast "Serra Angel"] (fun r => [onField r "Serra Angel" == 1, tappedLands r == 5]) (fix := outside ["Serra Angel"]),
  p "The Holodeck, a land from outside" { field := ["The Holodeck"] } [.play "Bajor"] (fun r => [onField r "Bajor" == 1, r.life 0 == 21]) (fix := outside ["Bajor"]),
  p "The Holodeck, once in all" { field := ["The Holodeck"], yard := ["Bear Cub"] } [.cast "Bear Cub", .resolve, .cast "Serra Angel"]
    (fun r => [onField r "Bear Cub" == 1, onField r "Serra Angel" == 1, r.game.turn == 7]) (fix := outside ["Serra Angel"]),
  cant <| p "The Holodeck and an instant" { field := ["The Holodeck"], yard := ["Opt"] } [.cast "Opt"] fun r => [yard r "Opt" == 1],
  p "Isolinear Processor, a spell" { field := ["Isolinear Processor"], hand := ["Tricorder"], noLands := true } [.cast "Tricorder"] fun r => [onField r "Tricorder" == 1],
  p "Isolinear Processor, an ability" { field := ["Isolinear Processor", "Tricorder", "Bear Cub"], noLands := true } [.use "Tricorder", .pick ["Bear Cub"]] fun r => [r.pt "Bear Cub" == some (3, 3)],
  p "Isolinear Processor and a bear" { field := ["Isolinear Processor", "Forest"], hand := ["Bear Cub"], noLands := true } [.cast "Bear Cub"] fun r => [inHand r "Bear Cub" == 1],
  p "Isolinear Processor, cards" { field := ["Isolinear Processor"], hand := ["Opt"] } [.use "Isolinear Processor", .pick ["Opt"]] fun r => [yard r "Opt" == 1, r.handSize 0 == 1, tappedLands r == 2],
  p "Replicator" { hand := ["Replicator"] } [.cast "Replicator", .resolve, .use "Replicator", .pick ["Food"]]
    fun r => [onField r "Food" == 2, r.tapped "Replicator", ((r.named .battlefield "Food").filter fun o => (r.game.obj o).tapped).length == 1],
  p "Sickbay" { field := ["Sickbay"], hand := ["Bear Cub"] } [.cast "Bear Cub", .resolve, .wait .declareAttackers] fun r => [r.life 0 == 21, r.pt "Bear Cub" == some (4, 4)],
  p "Sickbay without a patient" { field := ["Sickbay", "Bear Cub"] } [.wait .declareAttackers] fun r => [r.life 0 == 20, r.pt "Bear Cub" == some (3, 3)],
  p "Tea, Earl Grey, Hot, damage" { hand := ["Tea, Earl Grey, Hot"] } [.cast "Tea, Earl Grey, Hot", .resolve, .use "Tea, Earl Grey, Hot", .pick ["mode 0"], .pick ["player 1"]]
    fun r => [r.handSize 0 == 1, r.life 1 == 18, r.life 0 == 20, yard r "Tea, Earl Grey, Hot" == 1],
  p "Tea, Earl Grey, Hot, life" { field := ["Tea, Earl Grey, Hot"] } [.use "Tea, Earl Grey, Hot", .pick ["mode 1"]] fun r => [r.life 0 == 23, tappedLands r == 2],
  p "Tricorder" { field := ["Tricorder", "Bear Cub"], library := ["Opt"] } [.use "Tricorder", .pick ["Bear Cub"], .resolve, .attack ["Bear Cub"], .pick ["Opt"], .wait .main2]
    fun r => [r.life 1 == 17, yard r "Opt" == 1],
  p "Type-2 Phaser" { hand := ["Type-2 Phaser"], theirs := ["Bear Cub"] } [.cast "Type-2 Phaser", .pick ["Bear Cub"]] fun r => [r.tapped "Bear Cub", r.counters "Bear Cub" .stun == 1],
  p "Type-2 Phaser in hand" { field := ["Type-2 Phaser", "Bear Cub"] } [.use "Type-2 Phaser", .pick ["Bear Cub"]] fun r => [r.pt "Bear Cub" == some (5, 2), tappedLands r == 3],
  p "U.S.S. Cerritos, Following Up" { hand := ["U.S.S. Cerritos, Following Up"] } [.cast "U.S.S. Cerritos, Following Up"] fun r => [onField r "Officer" == 2],
  p "U.S.S. Cerritos attacks" { field := ["U.S.S. Cerritos, Following Up"] } [.attack ["U.S.S. Cerritos, Following Up"], .wait .main2]
    (fun r => [r.life 1 == 16, r.has "U.S.S. Cerritos, Following Up" .flying]) (fix := charged "U.S.S. Cerritos, Following Up" 6),
  p "U.S.S. Enterprise-D, Galaxy-Class" { field := ["U.S.S. Enterprise-D, Galaxy-Class", "Bear Cub"], library := ["Opt"] }
    [.use "U.S.S. Enterprise-D, Galaxy-Class", .pick ["Bear Cub"], .resolve, .cast "Opt"]
    fun r => [r.counters "U.S.S. Enterprise-D, Galaxy-Class" charge == 2, yard r "Opt" == 1, r.tapped "Bear Cub"],
  p "U.S.S. Enterprise-D twice" { field := ["U.S.S. Enterprise-D, Galaxy-Class", "Bear Cub", "Fire Elemental"], library := ["Opt", "Stab"] }
    [.use "U.S.S. Enterprise-D, Galaxy-Class", .pick ["Bear Cub"], .resolve, .use "U.S.S. Enterprise-D, Galaxy-Class", .pick ["Fire Elemental"]]
    fun r => [r.counters "U.S.S. Enterprise-D, Galaxy-Class" charge == 7, exiled r "Opt" == 1, onTop r 1 == ["Stab"], r.pt "U.S.S. Enterprise-D, Galaxy-Class" == some (4, 5),
      r.has "U.S.S. Enterprise-D, Galaxy-Class" .flying, r.has "U.S.S. Enterprise-D, Galaxy-Class" .vigilance],
  p "Warp Core" { hand := ["Warp Core"], library := ["Opt", "Forest"] } [.cast "Warp Core", .yes, .pick ["Forest"]] fun r => [inHand r "Forest" == 1],
  p "Warp Core charges" { field := ["Warp Core", "Class-F Shuttlecraft"] } [.use "Warp Core", .pick ["Class-F Shuttlecraft"]] fun r => [r.counters "Class-F Shuttlecraft" charge == 2, tappedLands r == 1] ]

/-- One mana spell of each color -/
private def oneDrop : Color → String
  | .white => "Savannah Lions" | .blue => "Opt" | .black => "Diregraf Ghoul" | .red => "Boltwave" | .green => "Moopsy"

/-- A Planet enters tapped and gives 1 life, and it taps for both of its colors. -/
private def world (n : String) (a b : Color) : List Test := [
  p n { hand := [n] } [.play n] fun r => [r.tapped n, r.life 0 == 21],
  p s!"{n}'s mana" { field := [n, n], hand := [oneDrop a, oneDrop b], noLands := true } [.cast (oneDrop a), .resolve, .cast (oneDrop b)]
    fun r => [inHand r (oneDrop a) == 0, inHand r (oneDrop b) == 0, tappedLands r == 2] ]

private def worlds : List Test := world "Andoria" .blue .red ++ world "Bajor" .red .white ++ world "Cardassia Prime" .white .black ++ world "Earth, Sector 001" .green .blue ++
  world "Ferenginar" .black .green ++ world "Orion" .red .green ++ world "Qo'noS" .black .red ++ world "Risa" .green .white ++ world "Romulus" .blue .black ++ world "Vulcan" .white .blue

/-- The choice between 2 life and entering tapped -/
private def shock (n : String) : List Test := [
  p n { hand := [n] } [.play n, .yes] fun r => [!r.tapped n, r.life 0 == 18],
  p s!"{n}, tapped" { hand := [n] } [.play n, .no] fun r => [r.tapped n, r.life 0 == 20] ]

/-- An outpost taps for its color; early in the game it enters tapped, and nothing happens. -/
private def post (n : String) (c : Color) : List Test := [
  p s!"{n} early" { field := [n], hand := [n, oneDrop c], noLands := true } [.play n, .cast (oneDrop c)]
    fun r => [((r.named .battlefield n).filter fun o => (r.game.obj o).tapped).length == 2, inHand r (oneDrop c) == 0, r.life 0 == 20],
  p s!"{n}, surveil" { field := [n, n], hand := [n], library := ["Opt"], noLands := true, yard := ["Bear Cub"] } [.play n, .pick ["mode 1"], .pick ["Opt"]] fun r => [yard r "Opt" == 1, tappedLands r == 0] ]

/-- Leaves only the last ability of this permanent, so that a script can use a mana ability that isn't the first. -/
private def onlyLast (n : String) (g : Game) : Game := g.battlefield.foldl (init := g) fun g o =>
  if (g.obj o).card.name == n then g.modifyObj o fun ob =>
    { ob with card := { ob.card with front := { ob.card.front with abilities := ob.card.front.abilities.drop 1 } } } else g

private def lands : List Test := [
  p "Starfleet Academy" { field := ["Starfleet Academy", "Bear Cub", "Savannah Lions", "Serra Angel", "Vexing Drone", "Kirk, Commanding Officer",
      "Island", "Island", "Island", "Island", "Island"], noLands := true } [.special "use Starfleet Academy"]
    (fun r => [((r.game.player 0).mana.map (·.type)) == List.replicate 5 (.color .white), tappedLands r == 6]) (fix := onlyLast "Starfleet Academy"),
  p "Artificial Anomaly" { field := ["Artificial Anomaly"] } [.use "Artificial Anomaly"]
    fun r => [r.life 0 == 22, r.life 1 == 18, onField r "New Planet" == 1, r.tapped "New Planet", yard r "Artificial Anomaly" == 1, tappedLands r == 5],
  p "Colorless mana" { field := ["Artificial Anomaly", "Gaseous Anomaly", "Spatial Anomaly", "Subspace Anomaly", "Temporal Anomaly"], hand := ["Combadge", "Tea, Earl Grey, Hot"], noLands := true }
    [.cast "Combadge", .resolve, .cast "Tea, Earl Grey, Hot"] fun r => [onField r "Combadge" == 2, onField r "Tea, Earl Grey, Hot" == 1, tappedLands r == 5],
  p "Colorless mana from the other lands" { field := ["Starfleet Academy", "Unexplored Territory"], hand := ["Tea, Earl Grey, Hot"], noLands := true } [.cast "Tea, Earl Grey, Hot"]
    fun r => [onField r "Tea, Earl Grey, Hot" == 1],
  p "Gaseous Anomaly" { field := ["Gaseous Anomaly"] } [.use "Gaseous Anomaly"] fun r => [r.handSize 0 == 2, r.tapped "New Planet"],
  p "Spatial Anomaly" { field := ["Spatial Anomaly"], theirs := ["Bear Cub"] } [.use "Spatial Anomaly", .pick ["Bear Cub"]] fun r => [yard r "Bear Cub" == 1, r.tapped "New Planet"],
  p "Subspace Anomaly" { field := ["Subspace Anomaly"] } [.use "Subspace Anomaly"] fun r => [onField r "Officer" == 2, r.tapped "New Planet"],
  p "Temporal Anomaly" { field := ["Temporal Anomaly"], library := ["Opt", "Bear Cub", "Forest", "Stab"] } [.use "Temporal Anomaly", .yes, .pick ["Bear Cub"]]
    fun r => [inHand r "Bear Cub" == 1, yard r "Forest" == 1, yard r "Opt" == 1, r.tapped "New Planet"],
  p "New Planet's mana" { field := ["Subspace Anomaly", "Island"], hand := ["Opt"] } ([.use "Subspace Anomaly"] ++ nextMain) fun r => [!r.tapped "New Planet"],
  p "Unexplored Territory" { field := ["Unexplored Territory"], library := ["Opt", "Forest"] } [.use "Unexplored Territory", .pick ["Forest"]]
    fun r => [landCount r == 16, tappedLands r == 2, yard r "Unexplored Territory" == 1],
  p "Federation Outpost" { hand := ["Federation Outpost"] } [.play "Federation Outpost", .pick ["mode 0"]] fun r => [r.life 0 == 22, !r.tapped "Federation Outpost"],
  p "Ni'Var Science Academy" { field := ["Bear Cub"], hand := ["Ni'Var Science Academy"] } [.play "Ni'Var Science Academy", .pick ["mode 0"], .pick ["Bear Cub"]] fun r => [r.has "Bear Cub" .flying],
  p "Q Continuum" { field := ["Bear Cub"], hand := ["Q Continuum"] } [.play "Q Continuum", .pick ["mode 0"], .pick ["Bear Cub"]] fun r => [r.pt "Bear Cub" == some (3, 3), r.has "Bear Cub" .vigilance],
  p "Quark's Bar" { hand := ["Quark's Bar"] } [.play "Quark's Bar", .pick ["mode 0"]] fun r => [r.life 1 == 19],
  p "The Unicomplex" { hand := ["The Unicomplex"], yard := ["Bear Cub", "Opt"], library := ["Stab"] } [.play "The Unicomplex", .pick ["mode 0"], .pick ["Bear Cub"]] fun r => [onTop r 2 == ["Bear Cub", "Stab"]] ]

def other : List Test := artifacts ++ worlds ++ lands ++ post "Federation Outpost" .white ++ post "Ni'Var Science Academy" .blue ++ post "Q Continuum" .green ++ post "Quark's Bar" .red ++
  post "The Unicomplex" .black ++ ["Breeding Pool", "Godless Shrine", "Sacred Foundry", "Stomping Ground", "Watery Grave"].flatMap shock ++ rulings

end MTG.Test.TRK
