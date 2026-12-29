import MTG.Test.MSH.Common

/-! # Scenarios for Marvel Super Heroes: black cards -/

namespace MTG.Test.MSH
open MTG.Cards

private def black1 : List Test := [
  p "Agents of HYDRA" { field := ["Agents of HYDRA"], hand := ["Stab"] } [.cast "Stab", .pick ["Agents of HYDRA"]]
    fun r => [r.pt "Villain" == some (2, 1), r.has "Villain" .menace, hasType r "Villain" .villain],
  p "Arnim Zola, Bio-Fanatic" { field := ["Arnim Zola, Bio-Fanatic"], yard := ["Bear Cub", "Serra Angel"] } [.use "Arnim Zola, Bio-Fanatic"]
    fun r => [onField r "Villain" == 1, r.tapped "Villain", tappedLands r == 3],
  never <| p "Arnim Zola and a small graveyard" { field := ["Arnim Zola, Bio-Fanatic"], yard := ["Bear Cub", "Opt"] } [.use "Arnim Zola, Bio-Fanatic"] fun r => [onField r "Villain" == 0],
  p "Baron Helmut Zemo" { field := ["Baron Helmut Zemo"], hand := ["Agents of HYDRA"], library := ["Opt"] } [.cast "Agents of HYDRA"]
    fun r => [r.pt "Baron Helmut Zemo" == some (4, 4), yard r "Opt" == 1],
  -- BUG Baron Helmut Zemo boasts
  /- p "Baron Helmut Zemo boasts" { field := ["Baron Helmut Zemo"], yard := ["Super-Skrull", "Super-Skrull", "Super-Skrull", "Phyrexian Arena", "Doctor Doom", "Elektra, Daughter of the Hand", "Opt"] }
    [.attack ["Baron Helmut Zemo"], .wait .main2, .use "Baron Helmut Zemo",
      .pick ["Super-Skrull", "Super-Skrull", "Super-Skrull", "Phyrexian Arena", "Doctor Doom", "Elektra, Daughter of the Hand"],
      .pick ["Super-Skrull"], .pick ["Doctor Doom"], .pick ["Phyrexian Arena"]]
    fun r => [onField r "Super-Skrull" == 1, onField r "Doctor Doom" == 1, onField r "Doombot" == 2, onField r "Phyrexian Arena" == 1, r.game.exile.length == 6, yard r "Opt" == 1,
      r.pt "Baron Helmut Zemo" == some (3, 3)], -/
  never <| p "Baron Helmut Zemo, fourteen symbols" { field := ["Baron Helmut Zemo"], yard := ["Super-Skrull", "Super-Skrull", "Super-Skrull", "Super-Skrull", "Phyrexian Arena"] }
    [.attack ["Baron Helmut Zemo"], .wait .main2, .use "Baron Helmut Zemo"] fun r => [r.game.exile.length == 0],
  p "Baron Strucker, HYDRA Overlord" { field := ["Baron Strucker, HYDRA Overlord"], hand := ["Agents of HYDRA", "Aerial Doombot"], library := ["Opt"] }
    [.cast "Agents of HYDRA", .yes, .pick ["Opt"], .resolve, .cast "Aerial Doombot"]
    fun r => [r.pt "Agents of HYDRA" == some (2, 2), r.pt "Aerial Doombot" == some (1, 1), tappedLands r == 2, yard r "Opt" == 1],
  p "Baron Strucker waits" { field := ["Baron Strucker, HYDRA Overlord"], hand := ["Agents of HYDRA", "Aerial Doombot"], library := ["Opt"] }
    [.cast "Agents of HYDRA", .no, .resolve, .cast "Aerial Doombot", .yes] fun r => [r.pt "Agents of HYDRA" == some (1, 1), r.pt "Aerial Doombot" == some (2, 2)],
  p "Black Widow, Super Spy, a counter" { field := ["Black Widow, Super Spy"], theirLibrary := ["Forest", "Opt", "Bear Cub"] } [.attack ["Black Widow, Super Spy"], .yes, .wait .main2]
    fun r => [r.pt "Black Widow, Super Spy" == some (3, 2), exiled r "Forest" == 1, exiled r "Opt" == 1, inLibrary r "Bear Cub" == 1, r.has "Black Widow, Super Spy" .menace],
  p "Black Widow, Super Spy, a spell" { field := ["Black Widow, Super Spy", "Plains"], noLands := true, theirLibrary := ["Forest", "Opt"] } [.attack ["Black Widow, Super Spy"], .no, .wait .main2, .cast "Opt"]
    fun r => [r.pt "Black Widow, Super Spy" == some (2, 1), r.handSize 0 == 1, yard r "Opt" == 1],
  p "Construct a Cosmic Cube" { field := ["Construct a Cosmic Cube"], hand := ["Quick Study", "Opt"] } [.cast "Quick Study", .resolve, .cast "Opt"]
    fun r => [onField r "Villain" == 1, r.counters "Construct a Cosmic Cube" (.named "plan") == 1],
  p "Construct a Cosmic Cube, the seventh counter" { field := ["Construct a Cosmic Cube"], hand := ["Quick Study"], theirHand := ["Bear Cub"] }
    [.cast "Quick Study", .pick ["player 1"], .wait .endStep, .wait .upkeep, .wait .main1, .cast "Bear Cub"]
    (fun r => [yard r "Construct a Cosmic Cube" == 1, fieldOf r "Bear Cub" 1 == 1, r.game.turn == 6, r.asked.all (· == 0)]) (fix := withCounters "Construct a Cosmic Cube" (.named "plan") 6),
  p "Crossbones, Malicious Mercenary" { field := ["Crossbones, Malicious Mercenary"], hand := ["Agents of HYDRA", "Aerial Doombot"] } [.cast "Agents of HYDRA", .resolve, .cast "Aerial Doombot"]
    fun r => [r.life 1 == 18, r.pt "Crossbones, Malicious Mercenary" == some (4, 4), r.has "Crossbones, Malicious Mercenary" .deathtouch],
  p "Cruel Alliance" { hand := ["Cruel Alliance"], theirs := ["Bear Cub"] } [.cast "Cruel Alliance", .pick ["Bear Cub"]] fun r => [exiled r "Bear Cub" == 1, r.life 0 == 20],
  never <| p "Cruel Alliance, too expensive a creature" { field := ["Savannah Lions"], hand := ["Cruel Alliance"], theirs := ["Serra Angel"] } [.cast "Cruel Alliance", .no, .pick ["Serra Angel"]]
    fun r => [onField r "Serra Angel" == 1, r.life 0 == 20],
  p "Dark Deed" { hand := ["Dark Deed"], theirs := ["Serra Angel"] } [.cast "Dark Deed", .pick ["Serra Angel"]] fun r => [yard r "Serra Angel" == 1],
  p "Decoy Ploy, both" { hand := ["Decoy Ploy"], yard := ["Agents of HYDRA", "Agent of Atlas", "Bear Cub"] }
    [.cast "Decoy Ploy", .pick ["mode 0", "mode 1"], .pick ["Agents of HYDRA"], .pick ["Agent of Atlas"]] fun r => [r.handSize 0 == 2, yard r "Bear Cub" == 1],
  p "Decoy Ploy, a Hero" { hand := ["Decoy Ploy"], yard := ["Agents of HYDRA", "Agent of Atlas"] } [.cast "Decoy Ploy", .pick ["mode 1"], .pick ["Agent of Atlas"]]
    fun r => [inHand r "Agent of Atlas" == 1, r.handSize 0 == 1],
  p "Doctor Doom" { hand := ["Doctor Doom"] } [.cast "Doctor Doom", .wait .endStep, .wait .upkeep]
    fun r => [pts r "Doombot" == [(3, 3), (3, 3)], isType r "Doombot" .artifact, r.has "Doctor Doom" .indestructible, r.life 0 == 19, r.handSize 0 == 1],
  p "Doctor Doom alone" { field := ["Doctor Doom", "Goldvein Pick"], hand := ["Doom Reigns Supreme"] } [.resolve] fun r => [!r.has "Doctor Doom" .indestructible],
  p "Doctor Doom and a Plan" { field := ["Doctor Doom"], hand := ["Doom Reigns Supreme"] } [.cast "Doom Reigns Supreme"] fun r => [r.has "Doctor Doom" .indestructible],
  p "Doom Reigns Supreme" { field := ["Doom Reigns Supreme"], hand := ["Agents of HYDRA", "Bear Cub"] } [.cast "Agents of HYDRA", .resolve, .cast "Bear Cub"]
    fun r => [r.life 0 == 21, r.life 1 == 19, r.counters "Doom Reigns Supreme" (.named "plan") == 1],
  p "Doom Reigns Supreme, the fifth counter" { field := ["Doom Reigns Supreme"], hand := ["Agents of HYDRA"], theirLibrary := ["Serra Angel", "Forest", "Bear Cub", "Savannah Lions", "Opt", "Stab"] }
    [.cast "Agents of HYDRA", .pick ["player 1"], .pick ["Serra Angel"], .pick ["Bear Cub"]]
    (fun r => [fieldOf r "Serra Angel" 0 == 1, fieldOf r "Bear Cub" 0 == 1, exiled r "Savannah Lions" == 1, inLibrary r "Stab" == 1, tappedLands r == 2, yard r "Doom Reigns Supreme" == 1])
    (fix := withCounters "Doom Reigns Supreme" (.named "plan") 4),
  p "Elektra, Daughter of the Hand" { hand := ["Elektra, Daughter of the Hand"], theirs := ["Serra Angel", "Bear Cub"] } [.cast "Elektra, Daughter of the Hand", .pick ["Bear Cub"]]
    fun r => [yard r "Bear Cub" == 1, onField r "Serra Angel" == 1],
  p "Elektra, sneaking" { field := ["Savannah Lions"], hand := ["Elektra, Daughter of the Hand"], theirs := ["Bear Cub"] }
    [.attack ["Savannah Lions"], .wait .declareBlockers, .cast "Elektra, Daughter of the Hand" 1, .pick ["Savannah Lions"], .pick ["Bear Cub"], .wait .endCombat]
    fun r => [yard r "Bear Cub" == 1, inHand r "Savannah Lions" == 1, r.life 1 == 17, tappedLands r == 3]]

private def black2 : List Test := [
  p "Grim Reaper, Lethal Legionnaire" { field := ["Grim Reaper, Lethal Legionnaire"], yard := ["Serra Angel"] } [.attack ["Grim Reaper, Lethal Legionnaire"], .yes, .pick ["Serra Angel"], .wait .endCombat]
    fun r => [r.life 1 == 13, r.tapped "Serra Angel", r.counters "Serra Angel" .finality == 1, tappedLands r == 4],
  p "Grim Reaper, not paid" { field := ["Grim Reaper, Lethal Legionnaire"], yard := ["Serra Angel"] } [.attack ["Grim Reaper, Lethal Legionnaire"], .no, .wait .endCombat]
    fun r => [r.life 1 == 17, yard r "Serra Angel" == 1],
  p "Hour of Defeat" { hand := ["Hour of Defeat"], library := ["Opt"], theirs := ["Serra Angel"] } [.cast "Hour of Defeat", .pick ["Serra Angel"], .pick ["Opt"]] fun r => [yard r "Serra Angel" == 1, yard r "Opt" == 1],
  p "HYDRA Infiltration" { field := ["Bear Cub"], hand := ["HYDRA Infiltration"], theirHand := ["Opt", "Stab", "Serra Angel"] }
    [.cast "HYDRA Infiltration", .pick ["player 1"], .resolve, .attack ["Bear Cub"], .pick ["player 1"], .wait .endCombat]
    (fun r => [yard r "Opt" == 1, yard r "Stab" == 1, inHand r "Serra Angel" 1 == 1, r.life 1 == 17, r.life 0 == 21]) [.pick ["Opt", "Stab"]],
  p "HYDRA Infiltration and two attackers" { field := ["HYDRA Infiltration", "Bear Cub", "Savannah Lions"] } [.attack ["Bear Cub", "Savannah Lions"], .wait .endCombat] fun r => [r.life 1 == 16, r.life 0 == 20],
  p "HYDRA Troopers, a small graveyard" { hand := ["HYDRA Troopers"], library := ["Opt", "Bear Cub"], yard := ["Serra Angel"] } [.cast "HYDRA Troopers"]
    fun r => [yard r "Opt" == 1, yard r "Bear Cub" == 1, onField r "Villain" == 0],
  p "HYDRA Troopers, two creature cards" { hand := ["HYDRA Troopers"], library := ["Opt"], yard := ["Serra Angel", "Bear Cub"] } [.cast "HYDRA Troopers"]
    fun r => [inLibrary r "Opt" == 1, onField r "Villain" == 1, r.tapped "Villain"],
  p "Kingpin's Enforcers" { field := ["Kingpin's Enforcers", "Goldvein Pick", "Bear Cub"] } [.use "Kingpin's Enforcers", .pick ["Goldvein Pick"], .resolve, .use "Kingpin's Enforcers", .pick ["Bear Cub"]]
    fun r => [r.handSize 0 == 2, yard r "Goldvein Pick" == 1, yard r "Bear Cub" == 1, r.has "Kingpin's Enforcers" .lifelink],
  p "Klaw, Sonic Subjugator" { hand := ["Klaw, Sonic Subjugator"], yard := ["Bear Cub"], theirHand := ["Opt", "Serra Angel", "Forest"] }
    [.cast "Klaw, Sonic Subjugator", .pick ["player 1"], .pick ["Opt"]] (fun r => [yard r "Opt" == 1, inHand r "Serra Angel" 1 == 1, inHand r "Forest" 1 == 1]) [.pick ["Opt", "Forest"]],
  p "Klaw and an empty graveyard" { hand := ["Klaw, Sonic Subjugator"], theirHand := ["Opt", "Serra Angel"] }
    [.cast "Klaw, Sonic Subjugator", .pick ["player 1"]] (fun r => [yard r "Opt" == 1, inHand r "Serra Angel" 1 == 1]) [.pick ["Opt"]],
  p "Madame Masque" { hand := ["Madame Masque", "Think Twice"], library := ["Opt"] } [.cast "Madame Masque", .pick ["Opt"], .resolve, .cast "Think Twice"]
    fun r => [r.pt "Madame Masque" == some (4, 3), onField r "Villain" == 1],
  p "The Masters of Evil" { field := ["The Masters of Evil", "Agents of HYDRA", "Bear Cub"] } [.resolve]
    fun r => [r.pt "Agents of HYDRA" == some (3, 2), r.pt "The Masters of Evil" == some (5, 6), r.pt "Bear Cub" == some (2, 2)],
  p "The Masters of Evil, discarded" { hand := ["The Masters of Evil"], library := ["Bear Cub", "Phyrexian Arena", "Political Triumph"] } [.use "The Masters of Evil", .pick ["Political Triumph"]]
    fun r => [inHand r "Political Triumph" == 1, yard r "The Masters of Evil" == 1, tappedLands r == 2],
  p "M.O.D.O.K." { field := ["M.O.D.O.K.", "Bear Cub"], theirs := ["Serra Angel"], library := ["Opt"] } [.use "M.O.D.O.K."]
    fun r => [r.pt "Serra Angel" == some (3, 3), r.pt "Bear Cub" == some (2, 2), r.pt "M.O.D.O.K." == some (3, 3), r.life 0 == 17, r.has "M.O.D.O.K." .lifelink],
  p "M.O.D.O.K. in the other player's turn" { field := ["M.O.D.O.K."] } [.wait .endStep, .wait .upkeep, .use "M.O.D.O.K."] fun r => [r.life 0 == 17, r.game.turn == 7],
  p "Moonstone, Harsh Mistress" { field := ["Moonstone, Harsh Mistress"], hand := ["Chart a Course", "Bear Cub"] } [.cast "Chart a Course", .pick ["Bear Cub"], .yes, .resolve, .cast "Bear Cub"]
    fun r => [onField r "Bear Cub" == 1, r.handSize 0 == 2],
  p "Moonstone and a land on the next turn" { field := ["Moonstone, Harsh Mistress"], hand := ["Chart a Course", "Cryptic Caves"] }
    ([.cast "Chart a Course", .pick ["Cryptic Caves"], .yes] ++ nextMain ++ [.play "Cryptic Caves"]) fun r => [onField r "Cryptic Caves" == 1, r.game.turn == 7],
  p "Ninja of the Hand" { field := ["Ninja of the Hand"], theirHand := ["Opt"] } [.use "Ninja of the Hand"] fun r => [yard r "Opt" == 1, r.pt "Ninja of the Hand" == some (3, 3), r.has "Ninja of the Hand" .deathtouch],
  p "Project Deathlok Soldier" { yard := ["Project Deathlok Soldier"] } [.use "Project Deathlok Soldier", .resolve, .cast "Project Deathlok Soldier"]
    fun r => [r.pt "Project Deathlok Soldier" == some (1, 2), tappedLands r == 4],
  p "Red Room Recruit" { hand := ["Red Room Recruit"], library := ["Opt"] } [.cast "Red Room Recruit"] fun r => [r.pt "Red Room Recruit" == some (2, 3)],
  p "Robot Domination" { field := ["Robot Domination", "Bear Cub"], hand := ["Stab"] } [.cast "Stab", .pick ["Bear Cub"]]
    (fun r => [pts r "Robot Villain" == [(2, 2), (2, 2), (2, 2)], r.life 0 == 19, r.handSize 0 == 1, yard r "Robot Domination" == 1]) (fix := withCounters "Robot Domination" (.named "plan") 2),
  p "Robot Domination, two cards at once" { field := ["Robot Domination"], hand := ["HYDRA Troopers"], library := ["Bear Cub", "Serra Angel"] } [.cast "HYDRA Troopers"]
    fun r => [r.counters "Robot Domination" (.named "plan") == 1, r.life 0 == 19, r.handSize 0 == 1],
  p "Robot Domination and other cards" { field := ["Robot Domination"], hand := ["Opt"] } [.cast "Opt"] fun r => [r.counters "Robot Domination" (.named "plan") == 0, r.life 0 == 20],
  p "Ronin, Shadow Stalker" { field := ["Ronin, Shadow Stalker", "Vibranium Energy Daggers", "Forest"], noLands := true, theirs := ["Serra Angel"] }
    [.special "use Ronin, Shadow Stalker", .use "Vibranium Energy Daggers", .pick ["Ronin, Shadow Stalker"], .resolve, .use "Ronin, Shadow Stalker", .pick ["Serra Angel"]]
    fun r => [r.life 0 == 18, yard r "Serra Angel" == 1, yard r "Vibranium Energy Daggers" == 1, r.tapped "Ronin, Shadow Stalker"],
  p "Ronin's mana and another ability of an Equipment" { field := ["Ronin, Shadow Stalker", "Iron Man Armor"], noLands := true }
    [.special "use Ronin, Shadow Stalker", .use "Iron Man Armor" 0] fun r => [!isType r "Iron Man Armor" .creature, r.life 0 == 18],
  p "Ronin's mana and equip" { field := ["Ronin, Shadow Stalker", "Iron Man Armor"], noLands := true }
    [.special "use Ronin, Shadow Stalker", .use "Iron Man Armor" 1, .pick ["Ronin, Shadow Stalker"]] fun r => [r.pt "Ronin, Shadow Stalker" == some (5, 4)]]

private def black3 : List Test := [
  p "Roxxon Brutes" { field := ["Roxxon Brutes", "Bear Cub"], hand := ["Quick Study"] } [.cast "Quick Study", .pick ["Bear Cub"]] fun r => [r.pt "Bear Cub" == some (3, 3), r.has "Roxxon Brutes" .menace],
  p "Roxxon Brutes, landcycling" { hand := ["Roxxon Brutes"], library := ["Opt", "Swamp"] } [.use "Roxxon Brutes", .pick ["Swamp"]] fun r => [inHand r "Swamp" == 1],
  p "Stolen Stark Tech" { field := ["Bear Cub"], hand := ["Stolen Stark Tech"], theirHand := ["Hero's Downfall"] } [.cast "Stolen Stark Tech", .pick ["Bear Cub"], .resolve, .wait .main2]
    (fun r => [r.pt "Bear Cub" == some (3, 2), r.has "Bear Cub" .indestructible, yard r "Hero's Downfall" == 1]) [.wait .beginCombat, .cast "Hero's Downfall", .pick ["Bear Cub"]],
  p "Stolen Stark Tech, equip" { field := ["Stolen Stark Tech", "Bear Cub"] } [.use "Stolen Stark Tech", .pick ["Bear Cub"]] fun r => [r.pt "Bear Cub" == some (3, 2), !r.has "Bear Cub" .indestructible, tappedLands r == 1],
  p "Super-Skrull, a Wall and more power" { field := ["Super-Skrull"] } [.use "Super-Skrull" 0, .resolve, .use "Super-Skrull" 1]
    fun r => [r.pt "Wall" == some (0, 4), r.pt "Super-Skrull" == some (8, 9), tappedLands r == 7],
  p "Super-Skrull, damage and cards" { field := ["Super-Skrull"], theirs := ["Serra Angel"] } [.use "Super-Skrull" 2, .pick ["Serra Angel"], .resolve, .use "Super-Skrull" 3, .pick ["player 0"]]
    fun r => [yard r "Serra Angel" == 1, r.handSize 0 == 4, tappedLands r == 11],
  p "Swordsman, Sharp Scoundrel" { field := ["Swordsman, Sharp Scoundrel", "Goldvein Pick", "Bear Cub"], hand := ["Agents of HYDRA"], library := ["Opt"] }
    [.cast "Agents of HYDRA", .pick ["Goldvein Pick"], .pick ["Bear Cub"], .resolve, .attack ["Bear Cub"], .wait .endCombat]
    fun r => [r.pt "Bear Cub" == some (4, 4), r.life 1 == 16, yard r "Opt" == 1],
  p "Swordsman and a creature without Equipment" { field := ["Swordsman, Sharp Scoundrel", "Goldvein Pick", "Bear Cub"] } [.attack ["Bear Cub"], .wait .endCombat] fun r => [r.pt "Bear Cub" == some (2, 2)],
  p "Thunderbolts Conspiracy" { field := ["Thunderbolts Conspiracy", "Agents of HYDRA"], hand := ["Stab"] } [.cast "Stab", .pick ["Agents of HYDRA"]]
    fun r => [r.counters "Agents of HYDRA" .finality == 1, hasType r "Agents of HYDRA" .hero, hasType r "Agents of HYDRA" .villain, onField r "Villain" == 1],
  p "Thunderbolts Conspiracy, a second death" { field := ["Thunderbolts Conspiracy", "Agents of HYDRA"], hand := ["Stab", "Hero's Downfall"] }
    [.cast "Stab", .pick ["Agents of HYDRA"], .resolve, .cast "Hero's Downfall", .pick ["Agents of HYDRA"]] fun r => [exiled r "Agents of HYDRA" == 1, onField r "Villain" == 1],
  p "Too Evil to Stay Dead" { hand := ["Too Evil to Stay Dead"], yard := ["Bear Cub", "Serra Angel"] } [.cast "Too Evil to Stay Dead", .pick ["Bear Cub"]] fun r => [onField r "Bear Cub" == 1],
  never <| p "Too Evil to Stay Dead, too large" { hand := ["Too Evil to Stay Dead"], yard := ["Serra Angel"], field := ["Fire Elemental"] } [.cast "Too Evil to Stay Dead", .no, .pick ["Serra Angel"]]
    fun r => [yard r "Serra Angel" == 1],
  p "Too Evil to Stay Dead with teamwork" { hand := ["Too Evil to Stay Dead"], yard := ["Serra Angel"], field := ["Fire Elemental"] }
    [.cast "Too Evil to Stay Dead", .yes, .pick ["Serra Angel"], .pick ["Fire Elemental"]] fun r => [onField r "Serra Angel" == 1, r.tapped "Fire Elemental"],
  p "Unliving Legionnaire" { field := ["Unliving Legionnaire"], yard := ["Bear Cub"] } [.use "Unliving Legionnaire", .pick ["Bear Cub"]]
    fun r => [inHand r "Bear Cub" == 1, r.pt "Unliving Legionnaire" == some (5, 4), r.has "Unliving Legionnaire" .flying, tappedLands r == 7],
  p "Visions of Villainy" { field := ["Agents of HYDRA"], hand := ["Visions of Villainy"] } [.cast "Visions of Villainy"] fun r => [r.handSize 0 == 2, r.life 0 == 18, tappedLands r == 2],
  p "Visions of Villainy without a Villain" { hand := ["Visions of Villainy"] } [.cast "Visions of Villainy"] fun r => [r.handSize 0 == 2, tappedLands r == 3],
  p "Whiplash, Vengeful Engineer" { field := ["Whiplash, Vengeful Engineer", "Goldvein Pick", "S.H.I.E.L.D. Spy Kit"] }
    [.use "Goldvein Pick", .pick ["Whiplash, Vengeful Engineer"], .resolve, .use "S.H.I.E.L.D. Spy Kit", .pick ["Whiplash, Vengeful Engineer"], .resolve, .attack ["Whiplash, Vengeful Engineer"], .wait .endCombat]
    fun r => [r.life 1 == 14, r.life 0 == 22],
  p "Whiplash enters" { hand := ["Whiplash, Vengeful Engineer"] } [.cast "Whiplash, Vengeful Engineer"] fun r => [r.tapped "Whiplash, Vengeful Engineer"],
  p "Whiplash without Equipment" { field := ["Whiplash, Vengeful Engineer"] } [.attack ["Whiplash, Vengeful Engineer"], .wait .endCombat] fun r => [r.life 1 == 18, r.life 0 == 20],
  p "Widow's Bite" { hand := ["Widow's Bite"], theirs := ["Bear Cub"] } [.cast "Widow's Bite", .pick ["mode 1"], .pick ["Bear Cub"]] fun r => [yard r "Bear Cub" == 1],
  p "Widow's Bite with teamwork" { field := ["Atlantean Cavalry", "Bear Cub"], hand := ["Widow's Bite"], theirs := ["Serra Angel"] }
    [.cast "Widow's Bite", .yes, .pick ["mode 0", "mode 1"], .pick ["Bear Cub"], .pick ["Serra Angel"], .pick ["Atlantean Cavalry"]]
    fun r => [r.has "Bear Cub" .deathtouch, r.pt "Serra Angel" == some (2, 2), r.tapped "Atlantean Cavalry"],
  p "Yellowjacket, Heartless Marauder" { field := ["Yellowjacket, Heartless Marauder"], hand := ["Agents of HYDRA"] } [.cast "Agents of HYDRA", .resolve, .attack ["Yellowjacket, Heartless Marauder"], .wait .endCombat]
    fun r => [r.life 1 == 18, r.life 0 == 22, r.has "Yellowjacket, Heartless Marauder" .flying]]

/-- Awkward cases.  There are no published rulings for this set, so these follow from the rules named. -/
private def rulings : List Test := [
  p "Ruling: a creature that connives after it left" { hand := ["Madame Masque", "Unsummon"], library := ["Opt", "Forest"] } [.cast "Madame Masque", .once "Madame Masque", .cast "Unsummon", .pick ["Madame Masque"], .pick ["Opt"]] -- 701.50b
    fun r => [inHand r "Madame Masque" == 1, yard r "Opt" == 1, r.handSize 0 == 1],
  p "Ruling: indestructible doesn't help without toughness" { hand := ["Dark Deed"], theirs := ["Doctor Doom", "Aerial Doombot"] } [.cast "Dark Deed", .pick ["Doctor Doom"]] fun r => [yard r "Doctor Doom" == 1], -- 704.5f
  p "Ruling: Doctor Doom outlives the Doombot by one check" { hand := ["Avengers Disassembled"], theirs := ["Doctor Doom", "Aerial Doombot"] } [.cast "Avengers Disassembled", .pick ["mode 0"]] -- 704.3, 704.5g
    fun r => [yard r "Aerial Doombot" == 1, yard r "Doctor Doom" == 1],
  p "Ruling: a creature that enters attacking didn't attack" { field := ["Grim Reaper, Lethal Legionnaire"], yard := ["Kang, Temporal Tyrant"] } [.attack ["Grim Reaper, Lethal Legionnaire"], .yes, .pick ["Kang, Temporal Tyrant"], .wait .endCombat] -- 508.4
    fun r => [r.life 1 == 14, r.handSize 0 == 0, r.pt "Kang, Temporal Tyrant" == some (3, 4)],
  p "Ruling: a finality counter keeps a creature from dying" { field := ["Grim Reaper, Lethal Legionnaire"], hand := ["Hero's Downfall"], yard := ["Hellcat, Undying Vigilante"] } -- 122.1h
    [.attack ["Grim Reaper, Lethal Legionnaire"], .yes, .pick ["Hellcat, Undying Vigilante"], .wait .main2, .cast "Hero's Downfall", .pick ["Hellcat, Undying Vigilante"]]
    fun r => [r.life 1 == 15, exiled r "Hellcat, Undying Vigilante" == 1, onField r "Hellcat, Undying Vigilante" == 0],
  p "Ruling: Klaw and a hand that is too small" { hand := ["Klaw, Sonic Subjugator"], yard := ["Bear Cub", "Savannah Lions"], theirHand := ["Opt"] } [.cast "Klaw, Sonic Subjugator", .pick ["player 1"]] fun r => [yard r "Opt" == 1], -- 609.3
  p "Ruling: a token that dies is no card" { field := ["Robot Domination"], hand := ["Hire a Crew", "Stab"] } [.cast "Hire a Crew", .resolve, .cast "Stab", .pick ["Villain"]] -- 108.2b
    fun r => [r.counters "Robot Domination" (.named "plan") == 0, r.life 0 == 20, onField r "Villain" == 0],
  p "Ruling: Thunderbolts Conspiracy and a borrowed Villain" { field := ["Thunderbolts Conspiracy"], hand := ["Evil's Thrall", "Stab"], theirs := ["Agents of HYDRA"] } -- 603.10a, 110.2
    [.cast "Evil's Thrall", .pick ["Agents of HYDRA"], .resolve, .cast "Stab", .pick ["Agents of HYDRA"]]
    fun r => [fieldOf r "Agents of HYDRA" 1 == 1, fieldOf r "Villain" 0 == 1, r.counters "Agents of HYDRA" .finality == 1],
  p "Ruling: Whiplash is gone before the ability resolves" { field := ["Whiplash, Vengeful Engineer", "Goldvein Pick"], hand := ["Unsummon"] } -- 603.4, 608.2h
    [.use "Goldvein Pick", .pick ["Whiplash, Vengeful Engineer"], .resolve, .attack ["Whiplash, Vengeful Engineer"], .cast "Unsummon", .pick ["Whiplash, Vengeful Engineer"], .wait .endCombat]
    fun r => [r.life 1 == 19, r.life 0 == 21, inHand r "Whiplash, Vengeful Engineer" == 1],
  p "Ruling: one card for both modes" { hand := ["Decoy Ploy"], yard := ["Kid Loki"] } [.cast "Decoy Ploy", .pick ["mode 0", "mode 1"], .pick ["Kid Loki"], .pick ["Kid Loki"]] fun r => [inHand r "Kid Loki" == 1, r.handSize 0 == 1], -- 115.3
  p "Ruling: X is 0 in a graveyard" { hand := ["Too Evil to Stay Dead"], yard := ["The Ruinous Wrecking Crew"] } [.cast "Too Evil to Stay Dead", .pick ["The Ruinous Wrecking Crew"]] -- 107.3g, 202.3e
    fun r => [r.pt "The Ruinous Wrecking Crew" == some (2, 2)]]

def black : List Test := black1 ++ black2 ++ black3 ++ rulings

end MTG.Test.MSH
