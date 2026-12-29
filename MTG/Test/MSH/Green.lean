import MTG.Test.MSH.Common

/-! # Scenarios for Marvel Super Heroes: green cards -/

namespace MTG.Test.MSH
open MTG.Cards

private def green1 : List Test := [
  p "Ant-Man's Army, Food" { hand := ["Ant-Man's Army"] } [.cast "Ant-Man's Army", .pick ["Food"]] fun r => [onField r "Food" == 1, onField r "Treasure" == 0],
  p "Ant-Man's Army, Treasure" { hand := ["Ant-Man's Army"] } [.cast "Ant-Man's Army", .pick ["Treasure"]] fun r => [onField r "Food" == 0, onField r "Treasure" == 1],
  p "Call Damage Control, two modes" { hand := ["Call Damage Control"], yard := ["Goldvein Pick", "Bear Cub", "Phyrexian Arena", "Forest"] }
    [.cast "Call Damage Control", .pick ["mode 2", "mode 3"], .pick ["Phyrexian Arena"], .pick ["Forest"]] fun r => [inHand r "Phyrexian Arena" == 1, inHand r "Forest" == 1, r.handSize 0 == 2],
  p "Call Damage Control, one mode" { hand := ["Call Damage Control"], yard := ["Goldvein Pick", "Bear Cub"] } [.cast "Call Damage Control", .pick ["mode 0"], .pick ["Goldvein Pick"]]
    fun r => [inHand r "Goldvein Pick" == 1, r.handSize 0 == 1],
  p "Call Damage Control, the same card for both" { hand := ["Call Damage Control"], yard := ["Aerial Doombot", "Bear Cub"] }
    [.cast "Call Damage Control", .pick ["mode 0", "mode 1"], .pick ["Aerial Doombot"], .pick ["Aerial Doombot"]] fun r => [inHand r "Aerial Doombot" == 1, r.handSize 0 == 1],
  p "Claim the Kingdom" { field := ["Claim the Kingdom", "Bear Cub"], hand := ["Forest"] } [.play "Forest", .pick ["Bear Cub"]] fun r => [r.pt "Bear Cub" == some (3, 3), r.counters "Claim the Kingdom" (.named "plan") == 1],
  p "Claim the Kingdom, the fourth counter" { field := ["Claim the Kingdom", "Bear Cub", "Savannah Lions"], hand := ["Forest"] } [.play "Forest", .pick ["Bear Cub"], .pick ["Savannah Lions"]]
    (fun r => [r.pt "Bear Cub" == some (3, 3), r.has "Savannah Lions" .indestructible, yard r "Claim the Kingdom" == 1]) (fix := withCounters "Claim the Kingdom" (.named "plan") 3),
  p "Doc Samson, Super Psychiatrist" { field := ["Doc Samson, Super Psychiatrist", "Bear Cub"], hand := ["Snakeskin Veil"], theirs := ["Savannah Lions"] } [.cast "Snakeskin Veil", .pick ["Bear Cub"]] fun r => [r.pt "Bear Cub" == some (4, 4)],
  p "Doc Samson, mana" { field := ["Doc Samson, Super Psychiatrist"], hand := ["Quick Study"], noLands := true } [.cast "Quick Study"] fun r => [r.handSize 0 == 2],
  p "Earth's Mightiest Heroes" { hand := ["Earth's Mightiest Heroes"], library := ["Opt", "Serra Angel", "Bear Cub", "Forest", "Island", "Swamp", "Plains", "Mountain", "Fire Elemental"] }
    [.cast "Earth's Mightiest Heroes", .pick ["Serra Angel"]] fun r => [onField r "Serra Angel" == 1, yard r "Bear Cub" == 1, onTop r 1 == ["Fire Elemental"], r.game.players[0]!.graveyard.length == 8],
  p "Earth's Mightiest Heroes with teamwork" { field := ["Fire Elemental"], hand := ["Earth's Mightiest Heroes"], library := ["Opt", "Serra Angel", "Bear Cub", "Forest", "Island", "Swamp", "Plains", "Mountain"] }
    [.cast "Earth's Mightiest Heroes", .yes, .pick ["Fire Elemental"], .pick ["Serra Angel", "Bear Cub"]] fun r => [onField r "Serra Angel" == 1, onField r "Bear Cub" == 1, r.tapped "Fire Elemental", yard r "Opt" == 1],
  p "Epic Fight, both" { field := ["Bear Cub"], hand := ["Epic Fight"], theirs := ["Serra Angel"] } [.cast "Epic Fight", .pick ["mode 0", "mode 1"], .pick ["Bear Cub"], .pick ["Bear Cub"], .pick ["Serra Angel"]]
    fun r => [yard r "Serra Angel" == 1, yard r "Bear Cub" == 1],
  p "Epic Fight, twice the size" { field := ["Fire Elemental"], hand := ["Epic Fight"] } [.cast "Epic Fight", .pick ["mode 0"], .pick ["Fire Elemental"]] fun r => [r.pt "Fire Elemental" == some (10, 8)],
  p "Giant Growth" { field := ["Bear Cub"], hand := ["Giant Growth"] } [.cast "Giant Growth", .pick ["Bear Cub"]] fun r => [r.pt "Bear Cub" == some (5, 5)],
  p "Go Nuts!" { hand := ["Go Nuts!"], theirs := ["Bear Cub"] } [.cast "Go Nuts!", .pick ["mode 0"], .pick ["Bear Cub"]] fun r => [r.pt "Bear Cub" == some (3, 3)],
  p "Go Nuts! with teamwork" { field := ["Fire Elemental", "Bear Cub"], hand := ["Go Nuts!"], theirs := ["Savannah Lions"] }
    [.cast "Go Nuts!", .yes, .pick ["mode 0", "mode 1"], .pick ["Bear Cub"], .pick ["Bear Cub"], .pick ["Savannah Lions"], .pick ["Fire Elemental"]]
    fun r => [yard r "Savannah Lions" == 1, r.pt "Bear Cub" == some (3, 3), damageOn r "Bear Cub" == [2], tappedLands r == 1],
  p "Guerrilla Gorilla" { field := ["Guerrilla Gorilla"], theirs := ["Phyrexian Arena"] } [.use "Guerrilla Gorilla", .pick ["Phyrexian Arena"]] fun r => [yard r "Phyrexian Arena" == 1, yard r "Guerrilla Gorilla" == 1],
  never <| p "Guerrilla Gorilla and an artifact creature" { field := ["Guerrilla Gorilla"], theirs := ["Aerial Doombot"] } [.use "Guerrilla Gorilla", .pick ["Aerial Doombot"]] fun r => [onField r "Guerrilla Gorilla" == 1, r.has "Guerrilla Gorilla" .reach],
  p "Hellcat, Undying Vigilante" { field := ["Hellcat, Undying Vigilante"], hand := ["Burst Lightning"] } [.cast "Burst Lightning", .no, .pick ["Hellcat, Undying Vigilante"], .resolve, .attack ["Hellcat, Undying Vigilante"], .wait .endCombat]
    fun r => [r.pt "Hellcat, Undying Vigilante" == some (3, 3), r.life 1 == 17],
  p "Hellcat dies again" { field := ["Hellcat, Undying Vigilante"], hand := ["Burst Lightning", "Hero's Downfall"] }
    [.cast "Burst Lightning", .no, .pick ["Hellcat, Undying Vigilante"], .resolve, .cast "Hero's Downfall", .pick ["Hellcat, Undying Vigilante"]] fun r => [yard r "Hellcat, Undying Vigilante" == 1, onField r "Hellcat, Undying Vigilante" == 0],
  p "Hercules, Prince of Power" { hand := ["Hercules, Prince of Power"] } [.cast "Hercules, Prince of Power", .resolve, .use "Hercules, Prince of Power", .resolve, .attack ["Hercules, Prince of Power"], .wait .endCombat]
    fun r => [r.life 1 == 16, !r.tapped "Hercules, Prince of Power", r.has "Hercules, Prince of Power" .indestructible, tappedLands r == 5],
  p "Hercules on the next turn" { field := ["Hercules, Prince of Power"] } [.use "Hercules, Prince of Power", .wait .endStep, .wait .upkeep]
    fun r => [r.pt "Hercules, Prince of Power" == some (4, 4), !r.has "Hercules, Prince of Power" .indestructible, !r.has "Hercules, Prince of Power" .haste],
  p "Heroic Feast" { field := ["Bear Cub", "Savannah Lions", "Aegis Turtle", "Serra Angel"], hand := ["Heroic Feast"] }
    [.cast "Heroic Feast", .resolve, .use "Food", .pick ["Bear Cub", "Savannah Lions", "Aegis Turtle"]]
    fun r => [r.life 0 == 23, r.pt "Bear Cub" == some (3, 3), r.pt "Savannah Lions" == some (3, 2), r.pt "Aegis Turtle" == some (1, 6), r.pt "Serra Angel" == some (4, 4)],
  p "Hulkling, Burgeoning Bruiser" { field := ["Hulkling, Burgeoning Bruiser"], hand := ["Aegis Turtle", "Bear Cub"] } [.cast "Aegis Turtle", .resolve, .cast "Bear Cub"]
    fun r => [r.pt "Hulkling, Burgeoning Bruiser" == some (3, 4), r.has "Hulkling, Burgeoning Bruiser" .vigilance],
  p "Ka-Zar of the Savage Land" { hand := ["Ka-Zar of the Savage Land"], library := ["Forest", "Island"] } [.cast "Ka-Zar of the Savage Land", .resolve, .play "Forest"]
    fun r => [r.pt "Zabu" == some (3, 3), landCount r == 16, onTop r 1 == ["Island"], r.handSize 0 == 0],
  -- it has to be drawn first
  p "Ka-Zar and a creature on top" { field := ["Ka-Zar of the Savage Land", "Forest", "Forest"], library := ["Bear Cub"], noLands := true } [.cast "Bear Cub"] fun r => [r.game.turn == 7],
  p "Knight of Wundagore" { field := ["Knight of Wundagore", "Bear Cub"], hand := ["Snakeskin Veil", "Snakeskin Veil"] } [.cast "Snakeskin Veil", .pick ["Bear Cub"], .resolve, .cast "Snakeskin Veil", .pick ["Bear Cub"]]
    fun r => [r.pt "Bear Cub" == some (4, 4), r.pt "Knight of Wundagore" == some (3, 2), r.has "Knight of Wundagore" .trample],
  p "Knight of Wundagore and its own counter" { field := ["Knight of Wundagore"], hand := ["Snakeskin Veil"] } [.cast "Snakeskin Veil", .pick ["Knight of Wundagore"]] fun r => [r.pt "Knight of Wundagore" == some (3, 2)],
  p "Mister Hyde, Monster Within" { field := ["Mister Hyde, Monster Within"] } [.wait .endStep, .wait .main1, .wait .endStep, .pick ["mode 0"], .wait .main1]
    fun r => [r.pt "Mister Hyde, Monster Within" == some (3, 3), r.handSize 0 == 1, r.game.turn == 7],
  p "Mister Hyde removes a counter" { field := ["Mister Hyde, Monster Within", "Bear Cub"] } [.wait .endStep, .wait .main1, .wait .endStep, .pick ["mode 1"], .pick ["Bear Cub"], .wait .main1]
    (fun r => [r.pt "Bear Cub" == some (3, 3), r.handSize 0 == 2]) (fix := withCounters "Bear Cub" .p1p1 2)]

private def green2 : List Test := [
  p "Mole Man, Moloid Master" { field := ["Mole Man, Moloid Master"], yard := ["Forest", "Bear Cub"] } [.play "Forest"] fun r => [r.pt "Moloid" == some (1, 1), landCount r == 16, hasType r "Moloid" .minion],
  p "Mole Man's token attacks" { field := ["Mole Man, Moloid Master"], hand := ["Forest"], library := ["Opt", "Bear Cub"] } ([.play "Forest"] ++ nextMain ++ [.attack ["Moloid"], .yes, .wait .endCombat])
    fun r => [inHand r "Opt" == 1, yard r "Bear Cub" == 1, r.life 1 == 19],
  p "Pet Avengers" { hand := ["Pet Avengers"] } [.cast "Pet Avengers", .resolve, .use "Pet Avengers"] fun r => [r.pt "Pet Avengers" == some (5, 5), r.pt "Hero" == some (3, 2), r.has "Hero" .vigilance, tappedLands r == 7, r.has "Pet Avengers" .reach],
  p "Powerful Broker" { field := ["Powerful Broker", "Bear Cub"] } [.use "Powerful Broker", .pick ["Bear Cub"]]
    (fun r => [r.counters "Bear Cub" .p1p1 == 3, r.counters "Bear Cub" .stun == 2]) (fix := fun g => g.battlefield.foldl (init := g) fun g o =>
      if (g.obj o).card.name == "Bear Cub" then g.modifyObj o fun ob => { ob with counters := [(.p1p1, 2), (.stun, 1)] } else g),
  p "Powerful Broker and a player" { field := ["Powerful Broker"] } [.use "Powerful Broker", .pick ["player 1"]] (fun r => [playerHas r 1 .poison == 4])
    (fix := fun g => { g with players := g.players.modify 1 fun q => { q with counters := [(.poison, 3)] } }),
  p "Punishing Punch" { field := ["Bear Cub"], hand := ["Punishing Punch"], theirs := ["Serra Angel"] } [.cast "Punishing Punch", .pick ["Bear Cub"], .pick ["Serra Angel"]] fun r => [yard r "Serra Angel" == 1, tappedLands r == 3, damageOn r "Bear Cub" == [0]],
  p "Punishing Punch, two creature cards" { field := ["Bear Cub"], hand := ["Punishing Punch"], theirs := ["Serra Angel"], yard := ["Bear Cub", "Savannah Lions"] } [.cast "Punishing Punch", .pick ["Bear Cub"], .pick ["Serra Angel"]]
    fun r => [yard r "Serra Angel" == 1, tappedLands r == 1],
  p "Rapid Rescue" { hand := ["Rapid Rescue"], library := ["Opt", "Forest"] } [.cast "Rapid Rescue", .yes] fun r => [inHand r "Forest" == 1, yard r "Opt" == 1, r.life 0 == 22],
  p "Rapid Rescue without a permanent card" { hand := ["Rapid Rescue"], library := ["Opt", "Stab"] } [.cast "Rapid Rescue"] fun r => [r.handSize 0 == 0, r.life 0 == 22, yard r "Stab" == 1],
  p "Reptil, Dinomorpher" { field := ["Reptil, Dinomorpher"] } [.use "Reptil, Dinomorpher" 0]
    fun r => [r.pt "Reptil, Dinomorpher" == some (3, 5), r.has "Reptil, Dinomorpher" .reach, r.has "Reptil, Dinomorpher" .vigilance, hasType r "Reptil, Dinomorpher" .dinosaur, hasType r "Reptil, Dinomorpher" .hero, !hasType r "Reptil, Dinomorpher" .human],
  p "Reptil, the second shape" { field := ["Reptil, Dinomorpher"] } [.use "Reptil, Dinomorpher" 0, .resolve, .use "Reptil, Dinomorpher" 1] fun r => [r.pt "Reptil, Dinomorpher" == some (6, 6), r.has "Reptil, Dinomorpher" .trample, r.has "Reptil, Dinomorpher" .reach],
  p "Reptil on the next turn" { field := ["Reptil, Dinomorpher"] } [.use "Reptil, Dinomorpher" 0, .wait .endStep, .wait .upkeep] fun r => [r.pt "Reptil, Dinomorpher" == some (1, 2), hasType r "Reptil, Dinomorpher" .human],
  p "Restorative Technique" { field := ["Bear Cub"], hand := ["Restorative Technique"], library := ["Opt", "Forest"] } [.cast "Restorative Technique", .pick ["player 0"], .pick ["Bear Cub"], .pick ["Forest"]]
    fun r => [r.life 0 == 22, landCount r == 16, tappedLands r == 4, r.pt "Bear Cub" == some (3, 3)],
  p "Restorative Technique for the other player" { hand := ["Restorative Technique"], theirs := ["Bear Cub"], theirLibrary := ["Forest"] } [.cast "Restorative Technique", .pick ["player 1"], .pick []]
    (fun r => [r.life 1 == 22, landCount r 1 == 16, r.pt "Bear Cub" == some (2, 2)]) [.pick ["Forest"]],
  p "Rick Jones, Destined Sidekick" { field := ["Rick Jones, Destined Sidekick"], library := ["Speed, Young Avenger", "Phyrexian Arena", "Bear Cub", "Forest"] } [.use "Rick Jones, Destined Sidekick", .yes, .pick ["Phyrexian Arena"]]
    fun r => [inHand r "Phyrexian Arena" == 1, yard r "Speed, Young Avenger" == 1, r.handSize 0 == 1, r.game.players[0]!.graveyard.length == 3],
  p "Savage Land Dinosaur" { field := ["Savage Land Dinosaur"], hand := ["Savage Land Dinosaur"], library := ["Forest"] } [.use "Savage Land Dinosaur", .pick ["Forest"]] fun r => [inHand r "Forest" == 1, r.has "Savage Land Dinosaur" .trample],
  p "Serpent Specialist" { hand := ["Serpent Specialist"] } [.cast "Serpent Specialist", .resolve, .use "Serpent Specialist"] fun r => [r.pt "Serpent Specialist" == some (3, 3), tappedLands r == 4, r.has "Serpent Specialist" .deathtouch],
  p "Shang-Chi, Master of Kung Fu" { field := ["Shang-Chi, Master of Kung Fu"], hand := ["Stark Industries Executive"] } [.cast "Stark Industries Executive", .resolve, .special "use Shang-Chi, Master of Kung Fu", .use "Stark Industries Executive"]
    fun r => [onField r "Treasure" == 1, tappedLands r == 1, r.tapped "Shang-Chi, Master of Kung Fu"],
  never <| p "Shang-Chi's mana and a spell" { field := ["Shang-Chi, Master of Kung Fu"], hand := ["Bear Cub"], noLands := true } [.special "use Shang-Chi, Master of Kung Fu", .pick ["green"], .cast "Bear Cub"] fun r => [onField r "Bear Cub" == 0],
  p "Shang-Chi doesn't let creatures attack" { field := ["Shang-Chi, Master of Kung Fu"], hand := ["Bear Cub"] } [.cast "Bear Cub", .resolve, .attack ["Bear Cub"], .wait .endCombat] fun r => [r.life 1 == 20, !r.tapped "Bear Cub"],
  p "She-Hulk, Jade Defender" { hand := ["She-Hulk, Jade Defender"], theirs := ["Phyrexian Arena"] } [.cast "She-Hulk, Jade Defender", .resolve, .use "She-Hulk, Jade Defender", .pick ["Phyrexian Arena"]]
    fun r => [yard r "Phyrexian Arena" == 1, r.pt "She-Hulk, Jade Defender" == some (5, 5), tappedLands r == 6, r.has "She-Hulk, Jade Defender" .trample],
  p "She-Hulk, Jade Defender without a target" { field := ["She-Hulk, Jade Defender"], theirs := ["Phyrexian Arena"] } [.use "She-Hulk, Jade Defender", .pick []] fun r => [onField r "Phyrexian Arena" == 1, r.pt "She-Hulk, Jade Defender" == some (5, 5)],
  p "Super Strength" { field := ["Bear Cub"], hand := ["Super Strength"] } [.cast "Super Strength", .pick ["Bear Cub"]] fun r => [r.pt "Bear Cub" == some (6, 6), r.has "Bear Cub" .trample, r.has "Bear Cub" .ward],
  p "The Thing, Ben Grimm" { field := ["The Thing, Ben Grimm", "Speed, Young Avenger", "Bear Cub"] } [.attack ["The Thing, Ben Grimm", "Speed, Young Avenger"], .wait .main2] fun r => [r.life 1 == 11, r.pt "The Thing, Ben Grimm" == some (9, 9)],
  p "The Thing and another creature" { field := ["The Thing, Ben Grimm", "Bear Cub"] } [.attack ["Bear Cub"], .wait .main2] fun r => [r.pt "The Thing, Ben Grimm" == some (7, 7)],
  p "Tigra, Feline Fury" { hand := ["Tigra, Feline Fury", "Rapid Rescue"], library := ["Opt", "Stab"] } (theirMain ++ [.cast "Tigra, Feline Fury", .resolve, .cast "Rapid Rescue"])
    fun r => [r.pt "Tigra, Feline Fury" == some (3, 2), r.game.turn == 6, r.has "Tigra, Feline Fury" .trample],
  p "Training Regimen" { field := ["Training Regimen", "Bear Cub", "Savannah Lions"] } [.wait .beginCombat, .pick ["Bear Cub"], .attack ["Bear Cub"], .wait .endCombat] fun r => [r.life 1 == 17, r.has "Bear Cub" .trample, !r.has "Savannah Lions" .trample],
  p "The Unbeatable Squirrel Girl" { field := ["Forest", "Forest", "Forest"], hand := ["The Unbeatable Squirrel Girl"] } [.cast "The Unbeatable Squirrel Girl", .resolve, .use "The Unbeatable Squirrel Girl"]
    fun r => [onField r "Squirrel" == 3, r.pt "Squirrel" == some (1, 1)],
  p "The Unbeatable Squirrel Girl attacks" { field := ["The Unbeatable Squirrel Girl"] } [.attack ["The Unbeatable Squirrel Girl"], .wait .endCombat] fun r => [onField r "Squirrel" == 1, r.life 1 == 16],
  p "Undercover Skrull" { field := ["Undercover Skrull"], yard := ["Bear Cub", "Savannah Lions"], hand := ["Llanowar Elves"], noLands := true } [.cast "Llanowar Elves"]
    fun r => [r.pt "Undercover Skrull" == some (3, 3), hasType r "Undercover Skrull" .dinosaur, onField r "Llanowar Elves" == 1],
  p "Undercover Skrull, one creature card" { field := ["Undercover Skrull"], yard := ["Bear Cub"] } [.resolve] fun r => [r.pt "Undercover Skrull" == some (1, 1), !hasType r "Undercover Skrull" .dinosaur, hasType r "Undercover Skrull" .villain],
  p "Wakandan Royal Guard" { field := ["Speed, Young Avenger"], hand := ["Wakandan Royal Guard"] } [.cast "Wakandan Royal Guard", .pick ["Speed, Young Avenger"]] fun r => [r.pt "Speed, Young Avenger" == some (4, 4), r.has "Wakandan Royal Guard" .vigilance],
  p "Wakandan Royal Guard, itself" { hand := ["Wakandan Royal Guard"] } [.cast "Wakandan Royal Guard", .pick ["Wakandan Royal Guard"]] fun r => [r.pt "Wakandan Royal Guard" == some (5, 5)],
  p "Wakandan Royal Guard, not a Hero" { field := ["Bear Cub"], hand := ["Wakandan Royal Guard"] } [.cast "Wakandan Royal Guard", .pick ["Bear Cub"]] fun r => [r.pt "Bear Cub" == some (3, 3)],
  p "White Tiger, Ava Ayala" { hand := ["White Tiger, Ava Ayala"], theirs := ["Bear Cub", "Savannah Lions"] } [.cast "White Tiger, Ava Ayala", .resolve, .use "White Tiger, Ava Ayala"]
    fun r => [r.pt "The Tiger God" == some (4, 4), r.pt "White Tiger, Ava Ayala" == some (3, 3), tappedLands r == 6, hasType r "The Tiger God" .god]]

private def green3 : List Test := [
  p "White Tiger's token and one blocker" { field := ["White Tiger, Ava Ayala"], theirs := ["Bear Cub", "Savannah Lions"] } ([.use "White Tiger, Ava Ayala"] ++ nextMain ++ [.attack ["The Tiger God"], .wait .endCombat])
    (fun r => [r.life 1 == 20, yard r "Bear Cub" == 1, onField r "Savannah Lions" == 1]) [.block [("Bear Cub", "The Tiger God")]],
  p "White Tiger's token and two blockers" { field := ["White Tiger, Ava Ayala"], theirs := ["Bear Cub", "Savannah Lions"] } ([.use "White Tiger, Ava Ayala"] ++ nextMain ++ [.attack ["The Tiger God"], .wait .endCombat])
    (fun r => [r.life 1 == 16, onField r "Bear Cub" == 1]) [.block [("Bear Cub", "The Tiger God"), ("Savannah Lions", "The Tiger God")]],
  p "World War Hulk" { hand := ["World War Hulk", "Aegis Turtle", "Savage Land Dinosaur"] } [.cast "World War Hulk", .resolve, .cast "Savage Land Dinosaur" 1, .resolve, .cast "Aegis Turtle"]
    fun r => [onField r "Savage Land Dinosaur" == 1, tappedLands r == 6],
  p "World War Hulk, the later chapters" { field := ["Bear Cub"], hand := ["World War Hulk"] } ([.cast "World War Hulk"] ++ nextMain ++ [.pick ["Bear Cub"], .resolve] ++ nextMain ++ [.pick ["Bear Cub"], .resolve, .attack ["Bear Cub"], .wait .endCombat])
    fun r => [r.pt "Bear Cub" == some (10, 10), r.has "Bear Cub" .trample, r.life 1 == 10, yard r "World War Hulk" == 1, r.game.turn == 9]]

/-- Awkward cases.  There are no published rulings for this set, so these follow from the rules named. -/
private def rulings : List Test := [
  p "Ruling: a counter more than the last one" { field := ["Claim the Kingdom", "Doc Samson, Super Psychiatrist", "Bear Cub"], hand := ["Forest"] } [.play "Forest", .pick ["Bear Cub"], .pick ["Bear Cub"]] -- 122.7
    (fun r => [yard r "Claim the Kingdom" == 1, r.pt "Bear Cub" == some (4, 4), r.counters "Bear Cub" (.keyword .indestructible) == 2]) (fix := withCounters "Claim the Kingdom" (.named "plan") 3),
  p "Ruling: Doc Samson and a creature that enters with counters" { field := ["Doc Samson, Super Psychiatrist"], hand := ["The Ruinous Wrecking Crew"] } [.cast "The Ruinous Wrecking Crew", .num 2, .pick ["mode 1"], .pick ["player 1"]] -- 122.6
    fun r => [r.pt "The Ruinous Wrecking Crew" == some (5, 5), r.life 1 == 18],
  p "Ruling: Doc Samson and two kinds of counters" { field := ["Doc Samson, Super Psychiatrist", "Powerful Broker", "Bear Cub"] } [.use "Powerful Broker", .pick ["Bear Cub"]]
    (fun r => [r.counters "Bear Cub" .p1p1 == 4, r.counters "Bear Cub" .stun == 3]) (fix := fun g => g.battlefield.foldl (init := g) fun g o =>
      if (g.obj o).card.name == "Bear Cub" then g.modifyObj o fun ob => { ob with counters := [(.p1p1, 2), (.stun, 1)] } else g),
  p "Ruling: a token that is a copy of Hellcat" { field := ["Hellcat, Undying Vigilante"], hand := ["Multiversal Incursion", "Avengers Disassembled"] } -- 111.8
    [.cast "Multiversal Incursion", .resolve, .cast "Avengers Disassembled", .pick ["mode 0"]] fun r => [pts r "Hellcat, Undying Vigilante" == [(3, 3)]],
  p "Ruling: Hulkling has grown before the second look" { field := ["Hulkling, Burgeoning Bruiser", "Fire Elemental"], hand := ["Earth's Mightiest Heroes"], library := ["Volcanic Villain", "Volcanic Villain", "Opt", "Opt", "Opt", "Opt", "Opt", "Opt"] } -- 603.4
    [.cast "Earth's Mightiest Heroes", .yes, .pick ["Fire Elemental"], .pick ["Volcanic Villain", "Volcanic Villain"]] fun r => [onField r "Volcanic Villain" == 2, r.pt "Hulkling, Burgeoning Bruiser" == some (3, 4)],
  p "Ruling: a creature that is no longer there deals no damage" { field := ["Bear Cub"], hand := ["Punishing Punch"], theirs := ["Serra Angel"], theirHand := ["Hero's Downfall"] } [.cast "Punishing Punch", .pick ["Bear Cub"], .pick ["Serra Angel"]] -- 608.2b
    (fun r => [yard r "Bear Cub" == 1, damageOn r "Serra Angel" == [0]]) [.cast "Hero's Downfall", .pick ["Bear Cub"]],
  p "Ruling: Call Damage Control and a second target that left" { hand := ["Call Damage Control"], yard := ["Goldvein Pick", "Project Deathlok Soldier"] } -- 608.2b
    [.cast "Call Damage Control", .pick ["mode 0", "mode 1"], .pick ["Goldvein Pick"], .pick ["Project Deathlok Soldier"], .use "Project Deathlok Soldier"] fun r => [inHand r "Goldvein Pick" == 1, inHand r "Project Deathlok Soldier" == 1],
  p "Ruling: Call Damage Control and a first target that left" { hand := ["Call Damage Control"], yard := ["Bear Cub", "Project Deathlok Soldier"] } -- 608.2b
    [.cast "Call Damage Control", .pick ["mode 0", "mode 1"], .pick ["Project Deathlok Soldier"], .pick ["Bear Cub"], .use "Project Deathlok Soldier"] fun r => [inHand r "Bear Cub" == 1, inHand r "Project Deathlok Soldier" == 1],
  p "Ruling: a new base size and counters" { field := ["Reptil, Dinomorpher"], hand := ["Snakeskin Veil"] } [.cast "Snakeskin Veil", .pick ["Reptil, Dinomorpher"], .resolve, .use "Reptil, Dinomorpher" 0] fun r => [r.pt "Reptil, Dinomorpher" == some (4, 6)], -- 613.4b, 613.4c
  p "Ruling: The Thing strikes twice" { field := ["The Thing, Ben Grimm"], hand := ["Team Tactics"] } [.attack ["The Thing, Ben Grimm"], .wait .declareBlockers, .cast "Team Tactics", .pick ["The Thing, Ben Grimm"], .wait .main2] -- 510.4
    fun r => [r.life 1 == 4, r.pt "The Thing, Ben Grimm" == some (11, 11)],
  p "Ruling: other costs of a free spell" { hand := ["World War Hulk", "Titania, Rugged Rumbler"] } [.cast "World War Hulk", .resolve, .cast "Titania, Rugged Rumbler" 1, .pick ["mode 1"]] fun r => [onField r "Titania, Rugged Rumbler" == 1, tappedLands r == 7], -- 118.9d
  p "Ruling: Mister Hyde and no counter to remove" { field := ["Mister Hyde, Monster Within"] } [.wait .endStep, .wait .main1, .wait .endStep, .pick ["mode 1"], .wait .main1] fun r => [r.handSize 0 == 1, r.pt "Mister Hyde, Monster Within" == some (2, 2)], -- 609.3
  p "Ruling: power-up costs less only on the first turn" { hand := ["Serpent Specialist"] } ([.cast "Serpent Specialist"] ++ nextMain ++ [.use "Serpent Specialist"]) fun r => [r.pt "Serpent Specialist" == some (3, 3), tappedLands r == 4], -- 702.193a
  p "Ruling: a new object can power up again" { hand := ["Serpent Specialist", "Unsummon"] } [.cast "Serpent Specialist", .resolve, .use "Serpent Specialist", .resolve, .cast "Unsummon", .pick ["Serpent Specialist"], .resolve, .cast "Serpent Specialist", .resolve, .use "Serpent Specialist"] -- 400.7
    fun r => [r.pt "Serpent Specialist" == some (3, 3), tappedLands r == 9],
  p "Ruling: a power-up ability without its source" { field := ["Pet Avengers"], hand := ["Hero's Downfall"] } [.use "Pet Avengers", .cast "Hero's Downfall", .pick ["Pet Avengers"]] fun r => [yard r "Pet Avengers" == 1, onField r "Hero" == 1], -- 113.7a
  -- 707.2
  p "Ruling: a token copy has a mana cost to subtract" { field := ["Serpent Specialist"], hand := ["Multiversal Incursion"] } [.cast "Multiversal Incursion", .resolve, .use "Serpent Specialist" 1] fun r => [pts r "Serpent Specialist" == [(1, 1), (3, 3)], tappedLands r == 10]]

def green : List Test := green1 ++ green2 ++ green3 ++ rulings

end MTG.Test.MSH
