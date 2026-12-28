import MTG.Test.HOB.Rulings

/-! # Scenarios for The Hobbit: colorless cards and lands -/

namespace MTG.Test.HOB
open MTG.Cards

/-- One of the lands for two colors: it enters tapped, makes both colors, and strengthens a creature of a certain sort. -/
private def home (land mine other : String) (one two : String) : List Test := [
  p s!"{land} enters tapped" { hand := [land] } [.play land] fun r => [r.tapped land, landCount r == 16],
  p s!"{land} for one color" { field := [land], hand := [one], noLands := true } [.cast one] fun r => [inHand r one == 0, r.tapped land],
  p s!"{land} for the other color" { field := [land], hand := [two], noLands := true } [.cast two] fun r => [inHand r two == 0, r.tapped land],
  p s!"{land} is sacrificed" { field := [land, mine, other] } [.use land, .pick [other, mine]] fun r => [yard r land == 1, r.counters mine .p1p1 == 2, r.counters other .p1p1 == 0, tappedLands r == 4]]

private def first : List Test := [
  p "Long-Bodied Grey Dog" { hand := ["Long-Bodied Grey Dog"] } [.wait .upkeep, .cast "Long-Bodied Grey Dog"] fun r => [r.tapped "Treasure", r.has "Long-Bodied Grey Dog" .reach, r.game.turn == 6],
  p "Old Thrush" { hand := ["Old Thrush"], library := ["Opt", "Bear Cub", "Island"] } [.cast "Old Thrush", .yes, .pick ["Island"]] fun r => [r.life 0 == 22, onTop r 1 == ["Island"], r.has "Old Thrush" .flying],
  p "Old Thrush, no search" { hand := ["Old Thrush"], library := ["Opt", "Island"] } [.cast "Old Thrush", .no] fun r => [r.life 0 == 22, onTop r 2 == ["Opt", "Island"]],
  p "Troop of Ponies" { field := ["Troop of Ponies"], library := ["Opt", "Forest", "Island"] } [.use "Troop of Ponies", .pick ["Forest", "Island"], .pick ["Forest"]]
    fun r => [landCount r == 16, inHand r "Island" == 1, tappedLands r == 3, yard r "Troop of Ponies" == 1, inLibrary r "Opt" == 1],
  p "The Arkenstone" { field := ["The Arkenstone", "Bear Cub"], theirs := ["Savannah Lions"] } [.wait .endStep] fun r => [r.pt "Bear Cub" == some (3, 3), r.pt "Savannah Lions" == some (2, 1), r.handSize 0 == 1],
  p "The Arkenstone on another turn" { field := ["The Arkenstone"] } [.wait .endStep, .wait .upkeep, .wait .endStep] fun r => [r.handSize 0 == 1, r.game.turn == 7],
  p "Seek the Heart" { hand := ["The Arkenstone"], library := ["Bear Cub", "Thrór's Map", "Bard the Bowman"] } [.cast "The Arkenstone" 1, .pick ["Bear Cub", "Bard the Bowman"], .resolve, .cast "The Arkenstone"]
    fun r => [inHand r "Bard the Bowman" == 1, onField r "The Arkenstone" == 1, inLibrary r "Bear Cub" == 1, !away r "Seek the Heart"],
  p "The Black Arrow" { hand := ["The Black Arrow"], theirs := ["Shivan Dragon"] } [.wait .upkeep, .cast "The Black Arrow", .pick ["Shivan Dragon"]] fun r => [yard r "Shivan Dragon" == 1, r.game.turn == 6],
  p "The Black Arrow and no Dragon" { field := ["Bear Cub"], hand := ["The Black Arrow"], theirs := ["Serra Angel"] } [.cast "The Black Arrow", .pick ["Serra Angel"], .resolve, .use "The Black Arrow", .pick ["Bear Cub"]]
    fun r => [damageOn r "Serra Angel" == [1], r.pt "Bear Cub" == some (3, 3), r.has "Bear Cub" .reach, tappedLands r == 4],
  p "The Black Arrow and a player" { hand := ["The Black Arrow"] } [.cast "The Black Arrow", .pick ["player 1"]] fun r => [r.life 1 == 19],
  p "Dwarven Mattock" { field := ["Dwarven Mauler", "Bear Cub"], hand := ["Dwarven Mattock"], theirHand := ["Hero's Downfall"] } [.cast "Dwarven Mattock", .pick ["Bear Cub", "Dwarven Mauler"], .resolve]
    (fun r => [r.pt "Dwarven Mauler" == some (4, 3), yard r "Hero's Downfall" == 1]) [.once "Dwarven Mattock", .resolve, .cast "Hero's Downfall", .pick ["Dwarven Mauler"], .no],
  p "Dwarven Mattock equips" { field := ["Bear Cub", "Dwarven Mattock"] } [.use "Dwarven Mattock", .pick ["Bear Cub"]] fun r => [r.pt "Bear Cub" == some (4, 4), tappedLands r == 3],
  p "Giant's Boulder scries" { hand := ["Giant's Boulder"], library := ["Forest", "Opt", "Stab"] } [.cast "Giant's Boulder", .pick ["Forest", "Opt"]] fun r => [onTop r 1 == ["Stab"]],
  p "Giant's Boulder's mana" { field := ["Giant's Boulder", "Island"], hand := ["Savannah Lions"], noLands := true } [.special "use Giant's Boulder", .cast "Savannah Lions"] fun r => [onField r "Savannah Lions" == 1],
  p "Giant's Boulder destroys" { field := ["Giant's Boulder"], theirs := ["Phyrexian Arena"] } [.use "Giant's Boulder", .pick ["Phyrexian Arena"]] fun r => [yard r "Phyrexian Arena" == 1, yard r "Giant's Boulder" == 1, tappedLands r == 7],
  p "Glamdring, Foe-hammer" { field := ["Glamdring, Foe-hammer", "Bear Cub"], hand := ["Quick Study", "Little Bear"] } [.use "Glamdring, Foe-hammer", .pick ["Bear Cub"], .resolve, .cast "Quick Study", .resolve, .cast "Little Bear"]
    fun r => [tappedLands r == 6],
  p "Glamdring, unattached" { field := ["Glamdring, Foe-hammer", "Bear Cub"], hand := ["Quick Study"] } [.cast "Quick Study"] fun r => [tappedLands r == 3],
  p "Gleam of Death" { hand := ["Glamdring, Foe-hammer"], library := ["Opt", "Bear Cub", "Boltwave", "Forest", "Stab", "Thrór's Map", "Opt"] } [.cast "Glamdring, Foe-hammer" 1, .resolve]
    fun r => [inHand r "Opt" == 1, inHand r "Boltwave" == 1, inHand r "Stab" == 1, yardSize r 0 == 3, inLibrary r "Opt" == 1, away r "Gleam of Death"],
  p "Key to the Side-Door" { field := ["Key to the Side-Door", "Bear Cub"], theirs := ["Serra Angel"] } [.use "Key to the Side-Door", .pick ["Bear Cub"], .resolve] fun r => [!canBlock r "Serra Angel" "Bear Cub", tappedLands r == 2, r.tapped "Key to the Side-Door"],
  p "Key to the Side-Door and a second copy" { field := ["Key to the Side-Door", "Thrór's Map", "Bear Cub"], hand := ["Opt", "The Arkenstone", "Thrór's Map"] } [.use "Key to the Side-Door" 1, .pick ["Opt", "The Arkenstone", "Thrór's Map"]]
    fun r => [yard r "Thrór's Map" == 1, r.handSize 0 == 4, tappedLands r == 1],
  p "My Precious" { field := ["My Precious", "Bear Cub"], theirs := ["Serra Angel"] } [.use "My Precious", .pick ["Bear Cub"], .resolve] fun r => [r.has "Bear Cub" .hexproof, !canBlock r "Serra Angel" "Bear Cub", r.life 0 == 18, tappedLands r == 2],
  p "Allure of Power" { field := ["Bear Cub"], hand := ["My Precious"] } [.cast "My Precious" 1, .resolve, .cast "My Precious"] fun r => [yard r "Bear Cub" == 1, r.handSize 0 == 2, tappedLands r == 5, onField r "My Precious" == 1],
  p "Allure of Power without a creature" { hand := ["My Precious"] } [.cast "My Precious" 1] fun r => [inHand r "My Precious" == 1, !away r "Allure of Power"],
  p "Orcrist, Goblin-cleaver" { field := ["Orcrist, Goblin-cleaver", "Bear Cub", "Ordinary Bear", "Savannah Lions"], theirs := ["Little Bear"] } [.use "Orcrist, Goblin-cleaver", .pick ["Bear Cub"], .resolve, .attack ["Bear Cub"], .pick ["Bear"], .wait .endCombat]
    fun r => [r.life 1 == 16, onField r "Treasure" == 2, r.has "Bear Cub" .trample]]

private def second : List Test := [
  p "Sting, Bilbo's Sword" { field := ["Bear Cub"], hand := ["Sting, Bilbo's Sword"], theirs := ["Savannah Lions", "Serra Angel"] } [.wait .upkeep, .cast "Sting, Bilbo's Sword", .pick ["player 1"], .pick ["Bear Cub"]]
    fun r => [r.counters "Sting, Bilbo's Sword" .hone == 2, r.pt "Bear Cub" == some (4, 2), on r "Sting, Bilbo's Sword" "Bear Cub", r.game.turn == 6],
  p "Sting equips" { field := ["Sting, Bilbo's Sword", "Bear Cub"] } [.use "Sting, Bilbo's Sword", .pick ["Bear Cub"]] (fun r => [r.pt "Bear Cub" == some (3, 2), tappedLands r == 3]) (fix := withCounters "Sting, Bilbo's Sword" .hone 1),
  p "Thrór's Map" { hand := ["Thrór's Map"], library := ["Opt", "Island"] } [.cast "Thrór's Map", .pick ["Island"]] fun r => [inHand r "Island" == 1, inLibrary r "Opt" == 1],
  p "Thrór's Map at work" { field := ["Thrór's Map"], hand := ["Forest"], library := ["Opt"] } [.use "Thrór's Map", .pick ["Forest"]] fun r => [inHand r "Opt" == 1, yard r "Forest" == 1, tappedLands r == 2, r.tapped "Thrór's Map"],
  p "Well-Worn Spatula" { field := ["Bear Cub"], hand := ["Well-Worn Spatula"] } [.cast "Well-Worn Spatula", .resolve, .use "Well-Worn Spatula", .pick ["Bear Cub"]] fun r => [r.life 0 == 22, r.pt "Bear Cub" == some (3, 3), tappedLands r == 2],
  p "Elven Passage" { field := ["Elven Passage"], library := ["Opt", "Island"] } [.use "Elven Passage", .pick ["Island"]] fun r => [landCount r == 16, tappedLands r == 1, r.life 0 == 19, yard r "Elven Passage" == 1],
  p "Elven Passage and an Elf" { field := ["Elven Passage"], hand := ["Llanowar Elves"], library := ["Opt", "Island"] } [.use "Elven Passage", .pick ["Island"], .yes] fun r => [landCount r == 16, tappedLands r == 0, inHand r "Llanowar Elves" == 1],
  p "Hobbit Hole" { field := ["Hobbit Hole"], library := ["Opt", "Island"] } [.use "Hobbit Hole", .pick ["Island"]] fun r => [landCount r == 16, tappedLands r == 1, yard r "Hobbit Hole" == 1],
  p "Hobbit Hole, halflingcycling" { hand := ["Hobbit Hole"], library := ["Bear Cub", "The Sackville-Bagginses"] } [.use "Hobbit Hole", .pick ["Bear Cub", "The Sackville-Bagginses"]] fun r => [inHand r "The Sackville-Bagginses" == 1, yard r "Hobbit Hole" == 1, tappedLands r == 4],
  p "The Lonely Mountain" { hand := ["The Lonely Mountain"] } [.play "The Lonely Mountain"] fun r => [r.tapped "The Lonely Mountain"],
  p "The Lonely Mountain and an Equipment" { field := ["Well-Worn Spatula"], hand := ["The Lonely Mountain"] } [.play "The Lonely Mountain"] fun r => [!r.tapped "The Lonely Mountain"],
  p "The Lonely Mountain at work" { field := ["The Lonely Mountain", "Well-Worn Spatula", "Ragged Short Spear"] } [.use "The Lonely Mountain"] fun r => [r.pt "Dwarf" == some (2, 2), tappedLands r == 4],
  p "The Lonely Mountain at full price" { field := ["The Lonely Mountain"] } [.use "The Lonely Mountain"] fun r => [onField r "Dwarf" == 1, tappedLands r == 6]]

private def reprints : List Test := ["Plains", "Island", "Swamp", "Mountain", "Forest"].map fun n =>
  p s!"{n} from The Hobbit" { hand := [n], noLands := true } [.play n, .special s!"use {n}"] fun r => [r.tapped n, floating r == 1]

def other : List Test := first ++ second ++ reprints ++ rulings ++
  home "Elvenking's Halls" "Llanowar Elves" "Bear Cub" "Llanowar Elves" "Opt" ++
  home "Goblin-town" "Swab Goblin" "Bear Cub" "Diregraf Ghoul" "Boltwave" ++
  home "Iron Hills" "Dwarven Mauler" "Bear Cub" "Boltwave" "Savannah Lions" ++
  home "Lake-town" "Lake-town Lookout" "Bear Cub" "Savannah Lions" "Opt" ++
  home "Mirkwood" "Attercop" "Savannah Lions" "Diregraf Ghoul" "Llanowar Elves"

end MTG.Test.HOB
