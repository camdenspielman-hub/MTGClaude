import MTG.Test.TRK.Helpers

/-! # Scenarios for Star Trek: white cards -/

namespace MTG.Test.TRK
open MTG.Cards

private def first : List Test := [
  p "70,000 Light-Years from Home" { hand := ["70,000 Light-Years from Home"], theirs := ["Serra Angel"], theirLibrary := ["Opt", "Island"] }
    [.cast "70,000 Light-Years from Home", .pick ["Serra Angel"]]
    (fun r => [exiled r "Serra Angel" == 1, inHand r "Island" 1 == 1]) [.yes, .pick ["Island"]],
  p "70,000 Light-Years from Home and a Spacecraft" { hand := ["70,000 Light-Years from Home"], theirs := ["Oberth-Class Starship"], theirLibrary := ["Island"] }
    [.cast "70,000 Light-Years from Home", .pick ["Oberth-Class Starship"]]
    (fun r => [exiled r "Oberth-Class Starship" == 1, r.handSize 1 == 0]) [.no],
  p "Andromedan Automatons" { hand := ["Andromedan Automatons"], library := ["Andromedan Automatons", "Opt", "Andromedan Automatons"] }
    [.cast "Andromedan Automatons", .yes, .pick ["Andromedan Automatons", "Andromedan Automatons"]]
    fun r => [inHand r "Andromedan Automatons" == 2, r.handSize 0 == 2],
  p "Antagonist Incorporator" { field := ["Antagonist Incorporator", "Vexing Drone", "Bear Cub"] }
    [.attack ["Antagonist Incorporator", "Vexing Drone", "Bear Cub"], .yes, .yes, .wait .main2]
    fun r => [r.pt "Borg" == some (1, 1), onField r "Borg" == 2, tappedLands r == 2, r.life 1 == 14, isType r "Borg" .artifact],
  p "Antagonist Incorporator without paying" { field := ["Antagonist Incorporator"] } [.attack ["Antagonist Incorporator"], .no, .wait .main2]
    fun r => [onField r "Borg" == 0, tappedLands r == 0],
  p "Assembly Specialist" { hand := ["Assembly Specialist"] } [.cast "Assembly Specialist"] fun r => [r.pt "Borg" == some (1, 1), hasType r "Borg" .borg],
  p "Brad Boimler, Eager Ensign" { field := ["Brad Boimler, Eager Ensign", "Bear Cub"], hand := ["Test of Conviction"], theirs := ["Savannah Lions"] }
    [.attack ["Brad Boimler, Eager Ensign"], .wait .main2, .cast "Test of Conviction", .pick ["mode 0"]]
    fun r => [r.counters "Bear Cub" .p1p1 == 2, r.counters "Brad Boimler, Eager Ensign" .p1p1 == 2, r.life 0 == 22],
  p "Brad Boimler, untapped" { field := ["Brad Boimler, Eager Ensign", "Bear Cub"], hand := ["Test of Conviction"] }
    [.cast "Test of Conviction", .pick ["mode 0"]] fun r => [r.counters "Bear Cub" .p1p1 == 1],
  p "Brad Boimler and somebody else's creature" { field := ["Brad Boimler, Eager Ensign", "Bear Cub"], hand := ["Pure Energy"], theirs := ["Savannah Lions"] }
    [.attack ["Brad Boimler, Eager Ensign"], .wait .main2, .cast "Pure Energy", .pick ["Bear Cub", "Savannah Lions"]]
    fun r => [r.counters "Bear Cub" .p1p1 == 2, r.counters "Savannah Lions" .p1p1 == 1],
  p "Captain Benjamin Sisko" { field := ["Captain Benjamin Sisko"], hand := ["Command Decision", "Test of Conviction", "Opt"] }
    [.cast "Command Decision", .pick ["mode 1"], .resolve, .cast "Test of Conviction", .pick ["mode 1"], .resolve, .cast "Opt", .resolve, .wait .endStep]
    fun r => [r.pt "Officer" == some (1, 1), onField r "Officer" == 2],
  p "Captain Benjamin Sisko without a dilemma" { field := ["Captain Benjamin Sisko"] } toEnd fun r => [onField r "Officer" == 0],
  p "Captain Benjamin Sisko casts spells" { field := ["Captain Benjamin Sisko", "Starfleet Security"], library := ["Savannah Lions", "Bear Cub", "Goldvein Pick", "Serra Angel", "Forest", "Opt"] }
    [.use "Captain Benjamin Sisko", .pick ["Bear Cub"], .pick ["Savannah Lions"]]
    fun r => [onField r "Bear Cub" == 1, onField r "Savannah Lions" == 1, exiled r "Goldvein Pick" == 1, exiled r "Serra Angel" == 1, exiled r "Forest" == 1,
      onTop r 1 == ["Opt"], tappedLands r == 7],
  cant <| p "Captain Benjamin Sisko and an expensive spell" { field := ["Captain Benjamin Sisko", "Starfleet Security"], library := ["Serra Angel"] }
    [.use "Captain Benjamin Sisko", .pick ["Serra Angel"]] fun r => [exiled r "Serra Angel" == 1],
  p "Captain Jean-Luc Picard" { field := ["Captain Jean-Luc Picard"], hand := ["Bear Cub", "Oberth-Class Starship", "Opt"] }
    [.cast "Bear Cub", .resolve, .cast "Oberth-Class Starship", .resolve, .cast "Opt"]
    fun r => [r.pt "Bear Cub" == some (3, 3), r.pt "Captain Jean-Luc Picard" == some (2, 3), pts r "Officer" == [(some 2, some 2), (some 2, some 2)]],
  p "Captain Jean-Luc Picard fetches a Spacecraft" { field := ["Captain Jean-Luc Picard"] ++ only ["Starfleet Security"] 6, library := ["Opt", "Oberth-Class Starship", "Bear Cub"] }
    [.use "Captain Jean-Luc Picard", .pick ("Captain Jean-Luc Picard" :: only ["Starfleet Security"] 6), .pick ["Oberth-Class Starship"]]
    fun r => [r.counters "Oberth-Class Starship" charge == 7, r.pt "Oberth-Class Starship" == some (3, 3), r.tapped "Captain Jean-Luc Picard"],
  p "Command Decision destroys" { hand := ["Command Decision"], theirs := ["Serra Angel", "Bear Cub"] }
    [.cast "Command Decision", .pick ["mode 0"], .pick ["Serra Angel"]] fun r => [yard r "Serra Angel" == 1, r.handSize 0 == 0],
  p "Command Decision draws" { hand := ["Command Decision"] } [.cast "Command Decision", .pick ["mode 1"]] fun r => [r.handSize 0 == 1],
  cant <| p "Command Decision and a small creature" { hand := ["Command Decision"], theirs := ["Bear Cub"] }
    [.cast "Command Decision", .pick ["mode 0"], .pick ["Bear Cub"]] fun r => [onField r "Bear Cub" == 1],
  p "Command Subadjunct" { field := ["Command Subadjunct", "Vexing Drone", "Bear Cub"] }
    [.attack ["Command Subadjunct", "Vexing Drone", "Bear Cub"], .wait .main2]
    fun r => [!r.tapped "Command Subadjunct", !r.tapped "Vexing Drone", r.tapped "Bear Cub", r.life 1 == 14],
  p "Conquest Mission" { field := ["Conquest Mission"], hand := ["Goldvein Pick", "Bear Cub"] }
    [.cast "Goldvein Pick", .resolve, .cast "Bear Cub"] fun r => [r.counters "Conquest Mission" quest == 1, onField r "Borg" == 1],
  p "Conquest Mission, the sixth counter" { field := ["Conquest Mission"], hand := ["Goldvein Pick"] }
    [.cast "Goldvein Pick"] (fun r => [r.counters "Conquest Mission" quest == 6, onField r "Borg" == 2]) (fix := withCounters "Conquest Mission" quest 5),
  p "Deanna Troi, Psychic Counsel" { hand := ["Deanna Troi, Psychic Counsel", "Bear Cub", "Dragon Fodder"], theirHand := ["Resolute Reinforcements"] }
    [.cast "Deanna Troi, Psychic Counsel", .resolve, .cast "Bear Cub", .resolve, .cast "Dragon Fodder"]
    (fun r => [r.pt "Deanna Troi, Psychic Counsel" == some (2, 2), r.pt "Bear Cub" == some (3, 3), pts r "Goblin" == [(some 2, some 2), (some 2, some 2)],
      r.pt "Resolute Reinforcements" == some (1, 1)]) [.once "Bear Cub", .cast "Resolute Reinforcements"],
  p "DOT-7 Repair Squad" { field := ["DOT-7 Repair Squad", "Bear Cub"] } [.use "DOT-7 Repair Squad", .pick ["Bear Cub"]]
    (fun r => [!r.tapped "Bear Cub", r.has "DOT-7 Repair Squad" .flying]) (fix := tappedAtFirst "Bear Cub"),
  cant <| p "DOT-7 Repair Squad twice" { field := ["DOT-7 Repair Squad", "Bear Cub"] }
    [.use "DOT-7 Repair Squad", .pick ["Bear Cub"], .resolve, .use "DOT-7 Repair Squad", .wait .main2, .cast "Bear Cub"]
    fun r => [!r.tapped "Bear Cub"],
  cant <| p "DOT-7 Repair Squad in the wrong turn" { field := ["DOT-7 Repair Squad", "Bear Cub"], noLands := true }
    [.wait .endStep, .wait .upkeep, .use "DOT-7 Repair Squad", .pick ["Bear Cub"], .wait .main1 true, .cast "Bear Cub"]
    (fun r => [r.game.turn ≥ 7]),
  p "Dr. Beverly Crusher" { field := ["Dr. Beverly Crusher", "Ajani's Pridemate"], hand := ["Moment of Triumph"], theirs := ["Ajani's Pridemate"] }
    [.cast "Moment of Triumph", .pick ["Dr. Beverly Crusher"]]
    fun r => [r.counters "Dr. Beverly Crusher" .p1p1 == 2, pts r "Ajani's Pridemate" == [(some 4, some 4), (some 2, some 2)], r.life 0 == 22],
  p "Dr. Beverly Crusher and another trigger" { field := ["Dr. Beverly Crusher"], hand := ["Assembly Specialist"] }
    [.cast "Assembly Specialist"] fun r => [onField r "Borg" == 1],
  p "Dr. McCoy, Surly Surgeon" { field := ["Bear Cub"], hand := ["Dr. McCoy, Surly Surgeon", "Hero's Downfall"] }
    [.cast "Dr. McCoy, Surly Surgeon", .pick ["Bear Cub"], .resolve, .cast "Hero's Downfall", .pick ["Bear Cub"]]
    fun r => [r.pt "Bear Cub" == some (2, 2), r.counters "Bear Cub" .p1p1 == 0],
  p "Dr. McCoy saves a creature only once" { field := ["Dr. McCoy, Surly Surgeon", "Bear Cub"], hand := ["Hero's Downfall", "Stab"] }
    [.cast "Hero's Downfall", .pick ["Bear Cub"], .resolve, .cast "Stab", .pick ["Bear Cub"]]
    (fun r => [yard r "Bear Cub" == 1]) (fix := withCounters "Bear Cub" .p1p1 1),
  p "Dr. McCoy heals damage" { field := ["Dr. McCoy, Surly Surgeon", "Savannah Lions"], hand := ["Burst Lightning"] }
    [.cast "Burst Lightning", .no, .pick ["Savannah Lions"]]
    (fun r => [r.pt "Savannah Lions" == some (2, 1), damageOn r "Savannah Lions" == [0]]) (fix := withCounters "Savannah Lions" .p1p1 1),
  p "Dr. McCoy and everybody's destruction" { field := ["Dr. McCoy, Surly Surgeon", "Bear Cub", "Savannah Lions"], hand := ["Day of Judgment"] }
    [.cast "Day of Judgment"]
    (fun r => [r.pt "Bear Cub" == some (2, 2), yard r "Savannah Lions" == 1, yard r "Dr. McCoy, Surly Surgeon" == 1]) (fix := withCounters "Bear Cub" .p1p1 3),
  p "Emergency Medical Hologram" { field := ["Bear Cub"], hand := ["Emergency Medical Hologram"] } [.cast "Emergency Medical Hologram", .pick ["Bear Cub"]]
    fun r => [r.pt "Bear Cub" == some (3, 3), r.life 0 == 21, r.pt "Emergency Medical Hologram" == some (0, 1)] ]

private def second : List Test := [
  p "Excalbian Gamemaster" { field := ["Bajor"], hand := ["Excalbian Gamemaster", "Stab"] }
    [.cast "Excalbian Gamemaster", .resolve, .cast "Stab", .pick ["Officer"], .pick ["Excalbian Gamemaster"]]
    fun r => [onField r "Officer" == 5, r.pt "Excalbian Gamemaster" == some (7, 7)],
  p "Excalbian Gamemaster dies" { field := ["Excalbian Gamemaster", "Bear Cub"], hand := ["Hero's Downfall"], theirs := ["Savannah Lions"] }
    [.cast "Hero's Downfall", .pick ["Excalbian Gamemaster"], .pick ["Bear Cub"]] fun r => [r.pt "Bear Cub" == some (3, 3)],
  p "Federation Field Medic, counter" { field := ["Bear Cub"], hand := ["Federation Field Medic"] }
    [.cast "Federation Field Medic", .pick ["mode 0"], .pick ["Bear Cub"]] fun r => [r.pt "Bear Cub" == some (3, 3), r.has "Bear Cub" .vigilance, r.handSize 0 == 0],
  p "Federation Field Medic, card" { field := ["Bear Cub"], hand := ["Federation Field Medic"] }
    [.cast "Federation Field Medic", .pick ["mode 1"]] (fun r => [r.handSize 0 == 1]) (fix := withCounters "Bear Cub" .p1p1 1),
  p "Federation Field Medic, no card" { hand := ["Federation Field Medic"], theirs := ["Bear Cub"] }
    [.cast "Federation Field Medic", .pick ["mode 1"]] (fun r => [r.handSize 0 == 0]) (fix := withCounters "Bear Cub" .p1p1 1),
  p "Federation Resupply" { hand := ["Federation Resupply"], library := ["Opt", "Oberth-Class Starship", "Pacifism"] }
    [.cast "Federation Resupply", .pick ["Oberth-Class Starship"]] fun r => [inHand r "Oberth-Class Starship" == 1, yard r "Federation Resupply" == 1],
  p "Federation Resupply, beam me up" { field := ["Bear Cub"], yard := ["Federation Resupply"], library := ["Opt", "Oberth-Class Starship", "Pacifism"] }
    [.cast "Federation Resupply", .pick ["Bear Cub"], .pick ["Pacifism"]]
    fun r => [inHand r "Pacifism" == 1, inHand r "Bear Cub" == 1, exiled r "Federation Resupply" == 1, tappedLands r == 4],
  p "Federation Resupply without a creature" { yard := ["Federation Resupply"], library := ["Pacifism"] } [.cast "Federation Resupply"]
    fun r => [yard r "Federation Resupply" == 1],
  p "Free Borg Revolutionaries" { field := ["Bear Cub"], hand := ["Free Borg Revolutionaries"] } [.cast "Free Borg Revolutionaries"]
    fun r => [r.pt "Bear Cub" == some (3, 3), r.pt "Free Borg Revolutionaries" == some (5, 6)],
  p "Free Borg Revolutionaries, landcycling" { hand := ["Free Borg Revolutionaries"], library := ["Opt", "Bajor", "Forest"] }
    [.use "Free Borg Revolutionaries", .pick ["Forest"]] fun r => [inHand r "Forest" == 1, yard r "Free Borg Revolutionaries" == 1, tappedLands r == 2],
  p "Ghost of Illyria" { field := ["Bear Cub"], hand := ["Ghost of Illyria"] } [.cast "Ghost of Illyria", .pick ["Bear Cub"]]
    fun r => [exiled r "Bear Cub" == 1, r.has "Ghost of Illyria" .flying],
  p "Ghost of Illyria at the end" { field := ["Bear Cub"], hand := ["Ghost of Illyria"] } [.cast "Ghost of Illyria", .pick ["Bear Cub"], .wait .endStep]
    (fun r => [onField r "Bear Cub" == 1, r.counters "Bear Cub" .p1p1 == 0]) (fix := withCounters "Bear Cub" .p1p1 1),
  p "Hologram Janeway" { field := ["Hologram Janeway", "Fire Elemental", "Bear Cub"] } [.attack ["Bear Cub"], .pick ["Bear Cub"], .wait .main2]
    fun r => [r.pt "Bear Cub" == some (3, 3), r.life 1 == 17],
  p "Hologram Janeway without enough power" { field := ["Hologram Janeway", "Serra Angel"] } [.attack ["Serra Angel"], .wait .main2]
    fun r => [r.counters "Serra Angel" .p1p1 == 0, r.counters "Hologram Janeway" .p1p1 == 0],
  p "Malfunctioning Holodeck" { hand := ["Malfunctioning Holodeck", "Disenchant"], theirs := ["Serra Angel"] }
    [.cast "Malfunctioning Holodeck", .pick ["Serra Angel"], .resolve, .wait .main2, .cast "Disenchant", .pick ["Malfunctioning Holodeck"]]
    fun r => [controls r 1 "Serra Angel" == 1],
  p "Malfunctioning Holodeck and ward" { hand := ["Malfunctioning Holodeck"], theirs := ["Serra Angel"], theirHand := ["Disenchant"] }
    [.cast "Malfunctioning Holodeck", .pick ["Serra Angel"]]
    (fun r => [exiled r "Serra Angel" == 1, yard r "Disenchant" == 1, onField r "Malfunctioning Holodeck" == 1])
    [.wait .main2, .cast "Disenchant", .pick ["Malfunctioning Holodeck"], .no],
  p "The Measure of a Man" { hand := ["The Measure of a Man"], theirs := ["Serra Angel"] }
    ([.cast "The Measure of a Man", .pick ["Serra Angel"]] ++ nextMain)
    fun r => [exiled r "Serra Angel" == 1, onField r "Clue" == 1, r.life 0 == 20],
  p "The Measure of a Man ends" { hand := ["The Measure of a Man"], theirs := ["Serra Angel"] }
    ([.cast "The Measure of a Man", .pick ["Serra Angel"]] ++ nextMain ++ nextMain)
    fun r => [controls r 1 "Serra Angel" == 1, r.life 0 == 22, yard r "The Measure of a Man" == 1],
  p "Miles O'Brien, Transporter Ops" { field := ["Bear Cub"], hand := ["Miles O'Brien, Transporter Ops"] }
    [.cast "Miles O'Brien, Transporter Ops", .pick ["Bear Cub"], .wait .endStep] fun r => [inHand r "Bear Cub" == 1, r.handSize 0 == 2],
  p "Miles O'Brien returns nothing" { field := ["Bear Cub"], hand := ["Miles O'Brien, Transporter Ops"], theirs := ["Serra Angel"], theirHand := ["Unsummon"] }
    [.cast "Miles O'Brien, Transporter Ops", .pick [], .wait .endStep]
    (fun r => [onField r "Bear Cub" == 1, r.handSize 0 == 0, r.handSize 1 == 1]) [.wait .main2, .cast "Unsummon", .pick ["Serra Angel"]],
  p "Miles O'Brien on the other player's turn" { field := ["Miles O'Brien, Transporter Ops", "Bear Cub"], theirHand := ["Unsummon"] }
    [.wait .endStep, .wait .upkeep, .wait .endStep] (fun r => [r.handSize 0 == 2, r.game.turn == 6]) [.wait .main1 true, .cast "Unsummon", .pick ["Bear Cub"]],
  p "The Needs of the Many" { field := ["Bear Cub", "Savannah Lions"], hand := ["The Needs of the Many", "Burst Lightning"] }
    [.cast "The Needs of the Many", .pick ["Savannah Lions"], .resolve, .cast "Burst Lightning", .no, .pick ["player 0"]]
    fun r => [yard r "Savannah Lions" == 1, r.has "Bear Cub" .indestructible, r.has "Bear Cub" .hexproof, r.life 0 == 20, yard r "Burst Lightning" == 1,
      exiled r "The Needs of the Many" == 1],
  cant <| p "The Needs of the Many and a targeted player" { field := ["Savannah Lions"], hand := ["The Needs of the Many"], theirHand := ["Burst Lightning"] }
    [.cast "The Needs of the Many", .pick ["Savannah Lions"], .resolve] (fun r => [r.life 0 ≥ 18])
    [.wait .main2, .cast "Burst Lightning", .no, .pick ["player 0"], .cast "Burst Lightning"],
  p "Oberth-Class Starship" { field := ["Fire Elemental", "Bear Cub"], hand := ["Oberth-Class Starship"], library := ["Island", "Plains"] }
    [.cast "Oberth-Class Starship", .pick ["Plains"], .resolve, .use "Oberth-Class Starship", .pick ["Fire Elemental"], .resolve]
    fun r => [inHand r "Plains" == 1, r.counters "Oberth-Class Starship" charge == 5, !isType r "Oberth-Class Starship" .creature, r.tapped "Fire Elemental"],
  p "Oberth-Class Starship flies" { field := ["Oberth-Class Starship", "Bear Cub"] } [.use "Oberth-Class Starship", .pick ["Bear Cub"]]
    (fun r => [r.counters "Oberth-Class Starship" charge == 7, r.pt "Oberth-Class Starship" == some (2, 2), r.has "Oberth-Class Starship" .flying])
    (fix := charged "Oberth-Class Starship" 5),
  p "Peace in Our Time" { field := ["Peace in Our Time", "Bear Cub"] } [.yes, .wait .main2]
    fun r => [r.counters "Peace in Our Time" (.named "peace") == 1, r.handSize 0 == 1],
  cant <| p "Peace in Our Time and an attack" { field := ["Peace in Our Time"], theirs := ["Bear Cub"] } [.no]
    (fun r => [r.life 0 == 20, r.handSize 1 == 2, r.counters "Peace in Our Time" (.named "peace") == 1]) [.yes, .attack ["Bear Cub"]],
  p "Peace in Our Time declined" { field := ["Peace in Our Time", "Bear Cub"] } [.no, .attack ["Bear Cub"], .wait .main2]
    fun r => [r.life 1 == 18, r.handSize 0 == 0],
  p "Peace in Our Time wins" { field := ["Peace in Our Time"] } nextUpkeep (fun r => [r.won 0]) (fix := withCounters "Peace in Our Time" (.named "peace") 12),
  p "Peace in Our Time doesn't win yet" { field := ["Peace in Our Time"] } nextUpkeep (fun r => [r.game.outcome.isNone, r.game.turn == 7])
    (fix := withCounters "Peace in Our Time" (.named "peace") 11),
  p "Pet Sehlat" { field := ["Pet Sehlat", "Bear Cub"] } [.attack ["Pet Sehlat", "Bear Cub"], .wait .main2] fun r => [r.life 1 == 14],
  p "Pet Sehlat alone" { field := ["Pet Sehlat", "Bear Cub"] } [.attack ["Pet Sehlat"], .wait .main2] fun r => [r.life 1 == 20, !r.tapped "Pet Sehlat"],
  p "Picard, Leading by Example" { field := ["Picard, Leading by Example"], theirs := ["Bear Cub"] } [.use "Picard, Leading by Example", .pick ["Bear Cub"]]
    fun r => [r.pt "Bear Cub" == some (4, 4), r.tapped "Picard, Leading by Example", tappedLands r == 1],
  p "Primary Unimatrix Adjunct" { field := ["Primary Unimatrix Adjunct", "Vexing Drone", "Bear Cub"] }
    [.attack ["Primary Unimatrix Adjunct", "Vexing Drone", "Bear Cub"], .wait .main2] fun r => [r.life 1 == 10],
  p "Pure Energy" { field := ["Bear Cub", "Savannah Lions"], hand := ["Pure Energy"] } [.cast "Pure Energy", .pick ["Bear Cub", "Savannah Lions"]]
    fun r => [r.pt "Bear Cub" == some (3, 3), r.pt "Savannah Lions" == some (3, 2)],
  p "Pure Energy, beam me up" { field := ["Bear Cub", "Savannah Lions"], yard := ["Pure Energy"] }
    [.cast "Pure Energy", .pick ["Bear Cub"], .pick ["Savannah Lions"]]
    fun r => [r.pt "Bear Cub" == some (4, 4), inHand r "Savannah Lions" == 1, exiled r "Pure Energy" == 1, tappedLands r == 3],
  p "Rutherford, Upgraded Ensign" { hand := ["Rutherford, Upgraded Ensign", "Oberth-Class Starship"], library := ["Opt", "Opt", "Goldvein Pick", "Bear Cub", "Opt", "Forest", "Stab"] }
    [.cast "Rutherford, Upgraded Ensign", .pick ["Goldvein Pick"], .resolve, .cast "Oberth-Class Starship", .pick ["Rutherford, Upgraded Ensign"]]
    fun r => [inHand r "Goldvein Pick" == 1, r.pt "Rutherford, Upgraded Ensign" == some (3, 3), inLibrary r "Bear Cub" == 1] ]

private def third : List Test := [
  p "Saavik, Stoic Student" { field := ["Bear Cub", "Free Borg Revolutionaries"], hand := ["Saavik, Stoic Student"], theirs := ["Serra Angel"] }
    [.attack ["Bear Cub"], .wait .declareBlockers, .cast "Saavik, Stoic Student", .pick ["Serra Angel"]]
    (fun r => [damageOn r "Serra Angel" == [3]]) [.block [("Serra Angel", "Bear Cub")]],
  p "Saavik and an attacker" { hand := ["Saavik, Stoic Student"], theirs := ["Bear Cub"] }
    (attacked ++ [.cast "Saavik, Stoic Student", .pick ["Bear Cub"], .wait .main2])
    (fun r => [yard r "Bear Cub" == 1, r.life 0 == 20, r.game.turn == 6]) (theirAttack ["Bear Cub"]),
  p "Set Phasers to . . . stun" { hand := ["Set Phasers to . . ."], theirs := ["Serra Angel"] }
    [.cast "Set Phasers to . . .", .pick ["mode 0"], .pick ["Serra Angel"]] fun r => [r.tapped "Serra Angel", r.counters "Serra Angel" .stun == 1],
  p "Set Phasers to . . . kill" { hand := ["Set Phasers to . . ."], theirs := ["Bear Cub", "Savannah Lions"] }
    (attacked ++ [.cast "Set Phasers to . . .", .pick ["mode 1"], .pick ["Bear Cub"], .wait .main2])
    (fun r => [yard r "Bear Cub" == 1, r.life 0 == 20]) (theirAttack ["Bear Cub"]),
  p "Shields Up!" { field := ["Bear Cub"], hand := ["Shields Up!"] } [.cast "Shields Up!", .pick ["Bear Cub"]]
    fun r => [r.pt "Bear Cub" == some (3, 3), r.has "Bear Cub" .hexproof, r.has "Bear Cub" .indestructible],
  p "Shields Up! on an artifact" { field := ["Goldvein Pick"], hand := ["Shields Up!"] } [.cast "Shields Up!", .pick ["Goldvein Pick"]]
    fun r => [r.counters "Goldvein Pick" .p1p1 == 0, r.has "Goldvein Pick" .indestructible],
  p "Shuttle Ace" { field := ["Shuttle Ace"] } [.attack ["Shuttle Ace"], .wait .main2] fun r => [r.life 0 == 22, r.life 1 == 16, r.has "Shuttle Ace" .flying],
  p "Shuttle Ace on the ground" { field := ["Shuttle Ace"] } [.wait .endStep, .wait .upkeep] fun r => [!r.has "Shuttle Ace" .flying],
  p "Sulu, Space Swashbuckler" { field := ["Sulu, Space Swashbuckler"], hand := ["Tricorder"] }
    [.cast "Tricorder", .resolve, .attack ["Sulu, Space Swashbuckler"], .wait .main2] fun r => [r.handSize 0 == 1, r.has "Sulu, Space Swashbuckler" .firstStrike],
  p "Sulu and other arrivals" { field := ["Sulu, Space Swashbuckler", "Tricorder"], hand := ["Bear Cub"] }
    [.cast "Bear Cub", .resolve, .attack ["Sulu, Space Swashbuckler"], .wait .main2] fun r => [r.handSize 0 == 0],
  p "Tactical Officer" { field := ["Tactical Officer", "Fire Elemental", "Savannah Lions"] } [.attack ["Tactical Officer", "Savannah Lions"], .wait .main2]
    fun r => [r.pt "Tactical Officer" == some (3, 2), !r.tapped "Tactical Officer", r.tapped "Savannah Lions", r.life 1 == 15],
  p "Tactical Officer without enough power" { field := ["Tactical Officer", "Fire Elemental"] } [.attack ["Tactical Officer"], .wait .main2]
    fun r => [r.pt "Tactical Officer" == some (2, 1), r.tapped "Tactical Officer"],
  p "Test of Conviction, counters" { field := ["Bear Cub", "Savannah Lions"], hand := ["Test of Conviction"], theirs := ["Serra Angel"] }
    [.cast "Test of Conviction", .pick ["mode 0"]] fun r => [r.pt "Bear Cub" == some (3, 3), r.pt "Savannah Lions" == some (3, 2), r.pt "Serra Angel" == some (4, 4)],
  p "Test of Conviction, cards" { hand := ["Test of Conviction"] } [.cast "Test of Conviction", .pick ["mode 1"]] fun r => [r.handSize 0 == 2, r.handSize 1 == 1],
  p "There's Coffee in that Nebula" { hand := ["There's Coffee in that Nebula"], library := ["Opt", "Serra Angel", "Forest", "Bear Cub", "Stab", "Plains"] }
    [.cast "There's Coffee in that Nebula", .pick ["Bear Cub"]] fun r => [inHand r "Bear Cub" == 1, r.handSize 0 == 1, onTop r 1 == ["Plains"]],
  cant <| p "There's Coffee in that Nebula and other cards" { hand := ["There's Coffee in that Nebula"], library := ["Opt", "Serra Angel", "Forest"] }
    [.cast "There's Coffee in that Nebula", .pick ["Opt", "Serra Angel", "Forest"]] fun r => [inHand r "Opt" == 0, inHand r "Serra Angel" == 0, inHand r "Forest" == 0],
  p "There's Coffee in that Nebula, beam me up" { field := ["Savannah Lions"], yard := ["There's Coffee in that Nebula"], library := ["Opt", "Plains"] }
    [.cast "There's Coffee in that Nebula", .pick ["Savannah Lions"], .pick ["Plains"]]
    fun r => [inHand r "Plains" == 1, inHand r "Savannah Lions" == 1, exiled r "There's Coffee in that Nebula" == 1],
  p "Troubling Tribbles" { field := ["Troubling Tribbles"], theirs := ["Bear Cub"] } (nextUpkeep ++ nextUpkeep)
    fun r => [onField r "Troubling Tribbles" == 4, !canBlock r "Troubling Tribbles" "Bear Cub"],
  p "Una Chin-Riley, Number One" { field := ["Una Chin-Riley, Number One", "Serra Angel"] } [.attack ["Serra Angel"], .pick ["Serra Angel"], .wait .main2]
    fun r => [r.life 1 == 14, r.pt "Serra Angel" == some (6, 4), r.has "Serra Angel" .firstStrike],
  p "Una Chin-Riley without enough power" { field := ["Una Chin-Riley, Number One", "Bear Cub"] } [.attack ["Bear Cub"], .wait .main2] fun r => [r.life 1 == 18],
  p "U.S.S. Enterprise-A, Free Spirit" { field := ["Fire Elemental", "Bear Cub"], hand := ["U.S.S. Enterprise-A, Free Spirit"] }
    [.cast "U.S.S. Enterprise-A, Free Spirit", .resolve, .use "U.S.S. Enterprise-A, Free Spirit", .pick ["Fire Elemental"], .resolve,
      .use "U.S.S. Enterprise-A, Free Spirit", .pick ["Bear Cub"]]
    fun r => [onField r "Officer" == 3, r.pt "U.S.S. Enterprise-A, Free Spirit" == some (5, 5), r.has "U.S.S. Enterprise-A, Free Spirit" .flying,
      r.has "U.S.S. Enterprise-A, Free Spirit" .lifelink, r.has "U.S.S. Enterprise-A, Free Spirit" .ward],
  p "U.S.S. Enterprise-A, ward" { field := ["U.S.S. Enterprise-A, Free Spirit"], theirHand := ["Disenchant"] } []
    (fun r => [onField r "U.S.S. Enterprise-A, Free Spirit" == 1, yard r "Disenchant" == 1]) [.cast "Disenchant", .pick ["U.S.S. Enterprise-A, Free Spirit"], .no],
  p "U.S.S. Excelsior, Cutting Edge" { hand := ["U.S.S. Excelsior, Cutting Edge"], theirs := ["Serra Angel", "Bear Cub"] }
    [.cast "U.S.S. Excelsior, Cutting Edge", .pick ["Serra Angel"]] (fun r => [yard r "Serra Angel" == 1]) (fix := tappedAtFirst "Serra Angel"),
  cant <| p "U.S.S. Excelsior and an untapped creature" { hand := ["U.S.S. Excelsior, Cutting Edge"], theirs := ["Bear Cub"] }
    [.cast "U.S.S. Excelsior, Cutting Edge", .pick ["Bear Cub"]] fun r => [onField r "Bear Cub" == 1],
  p "U.S.S. Excelsior attacks" { field := ["U.S.S. Excelsior, Cutting Edge"] } [.attack ["U.S.S. Excelsior, Cutting Edge"], .wait .main2]
    (fun r => [r.life 1 == 16, r.has "U.S.S. Excelsior, Cutting Edge" .flying]) (fix := charged "U.S.S. Excelsior, Cutting Edge" 8),
  p "Vexing Drone" { hand := ["Vexing Drone"], theirs := ["Serra Angel"] } [.cast "Vexing Drone", .pick ["Serra Angel"]] fun r => [r.tapped "Serra Angel"] ]

def white : List Test := first ++ second ++ third

end MTG.Test.TRK
