import MTG.Test.TRK.Helpers

/-! # Star Trek: situations that need a closer look -/

namespace MTG.Test.TRK
open MTG.Cards

/-- The other player waits for this permanent and then casts something at a target. -/
private def react (n spell target : String) : List Say := [.once n, .cast spell, .pick [target]]

/-- Power and toughness of a card wherever it is -/
private def ptIn (r : Result) (z : ZoneKind) (n : String) : List (Option Int × Option Int) :=
  (r.named z n).map fun o => let x := r.game.env.chars o; (x.power, x.toughness)

private def white : List Test := [
  p "Ruling: Boimler and two counters at once" { field := ["Brad Boimler, Eager Ensign", "Savannah Lions"], hand := ["Pure Energy"] }
    [.attack ["Brad Boimler, Eager Ensign"], .wait .main2, .cast "Pure Energy", .pick ["Savannah Lions"]] fun r => [r.counters "Savannah Lions" .p1p1 == 3],
  p "Ruling: Boimler is tapped twice" { field := ["Brad Boimler, Eager Ensign", "D'Vana Tendi, Optimistic Ensign", "Class-F Shuttlecraft"] }
    [.attack ["Brad Boimler, Eager Ensign"], .wait .main2, .use "D'Vana Tendi, Optimistic Ensign", .pick ["Brad Boimler, Eager Ensign"], .resolve,
      .use "Class-F Shuttlecraft", .pick ["Brad Boimler, Eager Ensign"]]
    fun r => [r.counters "Class-F Shuttlecraft" charge == 4],
  p "Ruling: Boimler and a permanent that enters with counters" { field := ["Brad Boimler, Eager Ensign", "Forest", "Island"], hand := ["Engineered Explosives"], noLands := true }
    [.attack ["Brad Boimler, Eager Ensign"], .wait .main2, .cast "Engineered Explosives", .num 2] fun r => [r.counters "Engineered Explosives" charge == 3],
  -- The seventh Officer is a token that came this turn.
  p "Ruling: Picard and an Officer who just arrived" { field := ["Captain Jean-Luc Picard", "Kirk, Commanding Officer", "Gray and Adira, Forever Joined", "Captain Jonathan Archer",
      "Saru, Unthreatened", "Dathon, His Heart Open"], hand := ["Bear Cub"], library := ["Opt", "D-7 Battle Cruiser"] }
    [.cast "Bear Cub", .resolve, .use "Captain Jean-Luc Picard", .pick ["D-7 Battle Cruiser"]] fun r => [r.counters "D-7 Battle Cruiser" charge == 7, r.tapped "Officer"],
  p "Ruling: Conquest Mission is gone with five counters" { field := ["Conquest Mission"], hand := ["Goldvein Pick"], theirHand := ["Disenchant"] } [.cast "Goldvein Pick"]
    (fun r => [onField r "Borg" == 1, yard r "Conquest Mission" == 1]) (react "Goldvein Pick" "Disenchant" "Conquest Mission") (withCounters "Conquest Mission" quest 5),
  p "Ruling: Conquest Mission is gone with six counters" { field := ["Conquest Mission"], hand := ["Goldvein Pick"], theirHand := ["Disenchant"] } [.cast "Goldvein Pick"]
    (fun r => [onField r "Borg" == 2, yard r "Conquest Mission" == 1]) (react "Goldvein Pick" "Disenchant" "Conquest Mission") (withCounters "Conquest Mission" quest 6),
  p "Ruling: Crusher and two creatures with lifelink" { field := ["Dr. Beverly Crusher", "Healer's Hawk", "Healer's Hawk"] } [.attack ["Healer's Hawk", "Healer's Hawk"], .wait .main2]
    fun r => [r.life 0 == 22, r.counters "Dr. Beverly Crusher" .p1p1 == 4],
  p "Ruling: Crusher dies while life is gained" { field := ["Dr. Beverly Crusher", "Healer's Hawk"], theirs := ["Serra Angel"] }
    [.attack ["Dr. Beverly Crusher", "Healer's Hawk"], .wait .main2] (fun r => [yard r "Dr. Beverly Crusher" == 1, r.life 0 == 21]) [.block [("Serra Angel", "Dr. Beverly Crusher")]],
  p "Ruling: McCoy can't stop a sacrifice" { field := ["Dr. McCoy, Surly Surgeon", "Bear Cub"], theirHand := ["Tribute to Hunger"] } [.pick ["Bear Cub"]]
    (fun r => [yard r "Bear Cub" == 1]) [.cast "Tribute to Hunger"] (withCounters "Bear Cub" .p1p1 1),
  p "Ruling: McCoy can't help without toughness" { field := ["Dr. McCoy, Surly Surgeon", "Bear Cub"], hand := ["Stab", "Stab"] }
    [.cast "Stab", .pick ["Bear Cub"], .resolve, .cast "Stab", .pick ["Bear Cub"]] (fun r => [yard r "Bear Cub" == 1]) (fix := withCounters "Bear Cub" .p1p1 1),
  p "Ruling: a hologram without a patient" { hand := ["Emergency Medical Hologram"], theirs := ["Bear Cub"], theirHand := ["Unsummon"] }
    [.cast "Emergency Medical Hologram", .pick ["Bear Cub"]] (fun r => [r.life 0 == 20, inHand r "Bear Cub" 1 == 1]) (react "Emergency Medical Hologram" "Unsummon" "Bear Cub"),
  p "Ruling: Ghost of Illyria and what was attached" { field := ["Bear Cub", "Goldvein Pick"], hand := ["Ghost of Illyria", "Pacifism"] }
    [.cast "Pacifism", .pick ["Bear Cub"], .resolve, .use "Goldvein Pick", .pick ["Bear Cub"], .resolve, .cast "Ghost of Illyria", .pick ["Bear Cub"], .wait .endStep]
    (fun r => [yard r "Pacifism" == 1, onField r "Goldvein Pick" == 1, r.pt "Bear Cub" == some (2, 2)]) (fix := withCounters "Bear Cub" .p1p1 1),
  -- The creatures had enough power when the attack was declared; that's all that counts.
  p "Ruling: Hologram Janeway and a smaller crew" { field := ["Hologram Janeway", "Fire Elemental"], theirHand := ["Unsummon"] }
    [.attack ["Hologram Janeway", "Fire Elemental"], .pick ["Hologram Janeway"], .wait .main2]
    (fun r => [r.counters "Hologram Janeway" .p1p1 == 1, r.life 1 == 16, inHand r "Fire Elemental" == 1]) [.wait .declareAttackers, .cast "Unsummon", .pick ["Fire Elemental"]],
  p "Ruling: Malfunctioning Holodeck is gone too early" { hand := ["Malfunctioning Holodeck"], theirs := ["Bear Cub"], theirHand := ["Disenchant"] }
    [.cast "Malfunctioning Holodeck", .pick ["Bear Cub"]] (fun r => [onField r "Bear Cub" == 1, yard r "Malfunctioning Holodeck" == 1])
    (react "Malfunctioning Holodeck" "Disenchant" "Malfunctioning Holodeck" ++ [.yes]),
  p "Ruling: The Measure of a Man with nobody to return" { hand := ["The Measure of a Man"], theirs := ["Bear Cub"] } ([.cast "The Measure of a Man", .pick []] ++ nextMain ++ nextMain)
    fun r => [r.life 0 == 22, onField r "Clue" == 1, onField r "Bear Cub" == 1],
  p "Ruling: Miles O'Brien, too late" { field := ["Miles O'Brien, Transporter Ops", "Savannah Lions"], hand := ["Unsummon"] } [.wait .endStep, .cast "Unsummon", .pick ["Savannah Lions"]]
    fun r => [inHand r "Savannah Lions" == 1, r.handSize 0 == 1],
  p "Ruling: Peace in Our Time is gone with twelve counters" { field := ["Peace in Our Time"], theirHand := ["Disenchant"] } nextUpkeep (fun r => [r.won 0])
    [.wait .main1 true, .wait .upkeep, .cast "Disenchant", .pick ["Peace in Our Time"]] (withCounters "Peace in Our Time" (.named "peace") 12),
  p "Ruling: two Pet Sehlats go out together" { field := ["Pet Sehlat", "Pet Sehlat"] } [.attack ["Pet Sehlat", "Pet Sehlat"], .wait .main2] fun r => [r.life 1 == 12],
  p "Ruling: Pet Sehlat goes on alone" { field := ["Pet Sehlat", "Bear Cub"], theirHand := ["Unsummon"] } [.attack ["Pet Sehlat", "Bear Cub"], .wait .main2]
    (fun r => [r.life 1 == 16]) [.wait .declareAttackers, .cast "Unsummon", .pick ["Bear Cub"]],
  p "Ruling: Picard's power as they left" { field := ["Picard, Leading by Example", "Bear Cub"], theirHand := ["Unsummon"] } [.use "Picard, Leading by Example", .pick ["Bear Cub"]]
    (fun r => [r.pt "Bear Cub" == some (4, 4)]) [.cast "Unsummon", .pick ["Picard, Leading by Example"]],
  p "Ruling: Primary Unimatrix Adjunct leaves in the middle of combat" { field := ["Primary Unimatrix Adjunct", "Vexing Drone"], theirHand := ["Disenchant"] }
    [.attack ["Vexing Drone"], .wait .main2] (fun r => [r.life 1 == 18]) [.wait .firstStrikeDamage, .cast "Disenchant", .pick ["Primary Unimatrix Adjunct"]],
  p "Ruling: Pure Energy loses a target" { field := ["Bear Cub", "Savannah Lions"], hand := ["Pure Energy"], theirHand := ["Unsummon"] } [.cast "Pure Energy", .pick ["Bear Cub", "Savannah Lions"]]
    (fun r => [r.counters "Bear Cub" .p1p1 == 1, inHand r "Savannah Lions" == 1]) [.cast "Unsummon", .pick ["Savannah Lions"]],
  p "Ruling: Sulu remembers Equipment that's gone" { field := ["Sulu, Space Swashbuckler"], hand := ["Goldvein Pick", "Disenchant"] }
    [.cast "Goldvein Pick", .resolve, .cast "Disenchant", .pick ["Goldvein Pick"], .resolve, .attack ["Sulu, Space Swashbuckler"], .wait .main2]
    fun r => [yard r "Goldvein Pick" == 1, r.handSize 0 == 1],
  p "Ruling: Troubling Tribbles are gone, but not their kind" { field := ["Troubling Tribbles"], theirHand := ["Stab"] } nextUpkeep
    (fun r => [yard r "Troubling Tribbles" == 1, onField r "Troubling Tribbles" == 1]) [.wait .main1 true, .wait .upkeep, .cast "Stab", .pick ["Troubling Tribbles"]],
  p "Ruling: Troubling Tribbles multiply" { field := ["Troubling Tribbles"] } (nextUpkeep ++ nextUpkeep ++ nextUpkeep) fun r => [onField r "Troubling Tribbles" == 8] ]

private def blueBlack : List Test := [
  p "Ruling: Anthropological Mission is gone with three counters" { field := ["Anthropological Mission"], hand := ["Opt"], theirHand := ["Disenchant"] } [.cast "Opt"]
    (fun r => [r.handSize 0 == 2, yard r "Anthropological Mission" == 1]) [.cast "Disenchant", .pick ["Anthropological Mission"]] (withCounters "Anthropological Mission" quest 3),
  p "Ruling: Anthropological Mission is gone with two counters" { field := ["Anthropological Mission"], hand := ["Opt"], theirHand := ["Disenchant"] } [.cast "Opt"]
    (fun r => [r.handSize 0 == 1, yard r "Anthropological Mission" == 1]) [.cast "Disenchant", .pick ["Anthropological Mission"]] (withCounters "Anthropological Mission" quest 2),
  p "Ruling: The Caretaker and a dilemma in the end step" { field := ["The Caretaker"], hand := ["Test of Courage"], yard := ["Opt"], theirLibrary := ["Serra Angel"] }
    [.wait .endStep, .cast "Test of Courage", .pick ["mode 0"], .pick ["Opt"]] fun r => [r.life 0 == 22, onField r "Serra Angel" == 0, r.count .library "Serra Angel" (some 1) == 1],
  p "Ruling: Dominion Saboteur arrives like the original" { field := ["Constable Odo"], hand := ["Dominion Saboteur"] } [.cast "Dominion Saboteur", .pick ["Constable Odo"], .pick ["mode 1"]]
    fun r => [onField r "Constable Odo" == 2, onField r "Clue" == 2],
  p "Ruling: Gwyndala's new Equipment doesn't enter" { field := ["Type-2 Phaser"], hand := ["Gwyndala, the Progeny"], theirs := ["Bear Cub"] }
    [.cast "Gwyndala, the Progeny", .resolve, .use "Gwyndala, the Progeny", .pick ["Type-2 Phaser"]] fun r => [onField r "Type-2 Phaser" == 2, !r.tapped "Bear Cub"],
  p "Ruling: Jett Reno's power as they left" { field := ["Jett Reno, Problem Solver"], library := ["Opt"], theirHand := ["Unsummon"] } [.attack ["Jett Reno, Problem Solver"], .wait .main2]
    (fun r => [inHand r "Jett Reno, Problem Solver" == 1, inHand r "Opt" == 1]) [.wait .declareAttackers, .cast "Unsummon", .pick ["Jett Reno, Problem Solver"]]
    (withCounters "Jett Reno, Problem Solver" .p1p1 3),
  -- The first choice counts as made, so all but the last are used up two turns later.
  p "Ruling: Kobayashi Maru Scenario without its target" { field := ["Kobayashi Maru Scenario"], theirs := ["Bear Cub"], theirHand := ["Unsummon"] }
    (nextUpkeep ++ [.pick ["mode 0"], .pick ["Bear Cub"]] ++ nextUpkeep ++ [.pick ["mode 1"]] ++ nextUpkeep ++ [.pick ["mode 2"]] ++ nextUpkeep)
    (fun r => [inHand r "Bear Cub" 1 == 1, r.won 1]) [.wait .main1 true, .wait .upkeep, .cast "Unsummon", .pick ["Bear Cub"]],
  p "Ruling: Data and a countered spell" { field := ["Lieutenant Commander Data"], hand := ["Opt"], theirHand := ["Negate"] } [.cast "Opt"]
    (fun r => [r.counters "Lieutenant Commander Data" .p1p1 == 2, r.handSize 0 == 0]) [.cast "Negate", .pick ["Opt"]],
  p "Ruling: Data and counters of two kinds" { field := ["Lieutenant Commander Data", "Bear Cub", "Savannah Lions"] } [.use "Lieutenant Commander Data"]
    (fun r => [r.counters "Bear Cub" .stun == 0, r.counters "Savannah Lions" .p1p1 == 0, r.handSize 0 == 1])
    (fix := fun g => withCounters "Bear Cub" .stun 1 (withCounters "Savannah Lions" .p1p1 2 g)),
  p "Ruling: Make It So without the permanent" { field := ["Bear Cub"], hand := ["Make It So"], theirHand := ["Unsummon"] }
    [.cast "Make It So", .pick ["mode 0"], .pick ["Bear Cub"], .pick ["player 0"]] (fun r => [r.handSize 0 == 3]) [.cast "Unsummon", .pick ["Bear Cub"]],
  p "Ruling: Mr. Spock doubles each card" { field := ["Mr. Spock, Science Officer", "Gaseous Anomaly"] } [.use "Gaseous Anomaly"] fun r => [r.handSize 0 == 4],
  p "Ruling: Rules of Acquisition, nothing to take" { hand := ["Rules of Acquisition"], theirs := ["Bear Cub"], theirHand := ["Unsummon"] }
    [.cast "Rules of Acquisition", .pick ["mode 0"], .pick ["Bear Cub"]] (fun r => [r.handSize 1 == 1, inHand r "Bear Cub" 1 == 1]) [.cast "Unsummon", .pick ["Bear Cub"]],
  p "Ruling: Rules of Acquisition, nothing to give" { field := ["Bear Cub"], hand := ["Rules of Acquisition"], theirHand := ["Unsummon"] }
    [.cast "Rules of Acquisition", .pick ["mode 1"], .pick ["player 1"], .pick ["Bear Cub"]] (fun r => [r.handSize 0 == 1, inHand r "Bear Cub" == 1]) [.cast "Unsummon", .pick ["Bear Cub"]],
  p "Ruling: Scotty goes along with a card's own transporter" { field := ["Scotty, Miracle Worker"], yard := ["Boarding Action"] } [.cast "Boarding Action", .pick ["Scotty, Miracle Worker"]]
    fun r => [inHand r "Scotty, Miracle Worker" == 1, onField r "Klingon Warrior" == 1, exiled r "Boarding Action" == 1],
  p "Ruling: Seven of Nine stays 7/9" { field := ["Seven of Nine, Unassimilated", "Bajor", "Vulcan"] } [.use "Seven of Nine, Unassimilated", .wait .endStep, .wait .upkeep]
    fun r => [r.pt "Seven of Nine, Unassimilated" == some (7, 9)],
  p "Ruling: Blastoneuron and three cards at once" { field := ["Blastoneuron"], hand := ["Rise of the Dark Realms"], yard := ["Bear Cub", "Savannah Lions", "Serra Angel"] }
    [.cast "Rise of the Dark Realms"] fun r => [onField r "Serra Angel" == 1, r.life 0 == 21, r.life 1 == 19],
  p "Ruling: numbers in every zone" { field := ["Vexing Drone", "Vexing Drone"], yard := ["Collective Drone"], hand := ["The Traveler", "Captain Pike, Fullness of Time"] } []
    fun r => [ptIn r .graveyard "Collective Drone" == [(some 2, some 2)], ptIn r .hand "The Traveler" == [(some 5, some 3)], ptIn r .hand "Captain Pike, Fullness of Time" == [(some 5, some 5)]],
  p "Ruling: an assimilated legend" { field := ["Death Is Irrelevant"], theirYard := ["The Doctor, EMH"] } [.wait .endStep, .pick ["The Doctor, EMH"], .resolve]
    fun r => [hasType r "The Doctor, EMH" .borg, !hasType r "The Doctor, EMH" .doctor, !hasType r "The Doctor, EMH" .illusion, isType r "The Doctor, EMH" .artifact,
      (r.named .battlefield "The Doctor, EMH").all fun o => (r.game.env.chars o).supertypes.contains .legendary],
  p "Ruling: De-evolve and a graveyard that shrinks" { hand := ["De-evolve"], yard := ["Opt", "Opt", "Opt", "Opt", "Opt", "Opt", "Opt"], theirs := ["Bear Cub"], theirHand := ["Test of Courage"] }
    [.cast "De-evolve", .pick ["Bear Cub"], .wait .endStep] (fun r => [onField r "Bear Cub" == 1, exiled r "Opt" == 1, r.life 1 == 22])
    [.wait .upkeep, .cast "Test of Courage", .pick ["mode 0"], .pick ["Opt"]],
  p "Ruling: Georgiou leaves at 0 life" { field := ["Georgiou, Terran Emperor"], life := 0, theirHand := ["Hero's Downfall"] } [] (fun r => [r.won 1])
    [.cast "Hero's Downfall", .pick ["Georgiou, Terran Emperor"]],
  p "Ruling: no life to pay with Georgiou" { field := ["Georgiou, Terran Emperor"], life := 0, hand := ["Watery Grave"] } [.play "Watery Grave"]
    fun r => [r.life 0 == 0, r.tapped "Watery Grave", r.game.outcome.isNone],
  p "Ruling: Kai Winn and mana" { field := ["Swamp", "Swamp"], hand := ["Kai Winn, Faithless Leader"], theirs := ["Llanowar Elves"], theirHand := ["Moopsy"], noLands := true }
    ([.cast "Kai Winn, Faithless Leader", .pick ["Llanowar Elves"]] ++ theirMain ++ [.resolve]) (fun r => [r.life 1 == 17, onField r "Moopsy" == 1]) [.wait .main1 true, .cast "Moopsy"],
  p "Ruling: Organic Avulsion Unit after the block" { field := ["Organic Avulsion Unit", "Vexing Drone"], theirs := ["Gigantosaurus"] }
    [.attack ["Vexing Drone"], .wait .declareBlockers, .use "Organic Avulsion Unit", .wait .main2] (fun r => [r.life 1 == 20, yard r "Vexing Drone" == 1])
    [.block [("Gigantosaurus", "Vexing Drone")]],
  p "Ruling: a finality counter and a hand" { field := ["Swamp", "Island"], yard := ["Storied Veteran"], hand := ["Unsummon"] } [.cast "Storied Veteran", .resolve, .cast "Unsummon", .pick ["Storied Veteran"]]
    fun r => [inHand r "Storied Veteran" == 1, exiled r "Storied Veteran" == 0],
  p "Ruling: Storied Veteran tries again" { yard := ["Storied Veteran"], theirHand := ["Essence Scatter"] } [.cast "Storied Veteran", .resolve, .cast "Storied Veteran"]
    (fun r => [r.counters "Storied Veteran" .finality == 1, yard r "Essence Scatter" == 1]) [.cast "Essence Scatter", .pick ["Storied Veteran"]],
  p "Ruling: He's Dead, Jim, but not here" { hand := ["He's Dead, Jim"], library := ["Opt"], theirs := ["Bear Cub"], theirHand := ["Unsummon"] } [.cast "He's Dead, Jim", .pick ["Bear Cub"]]
    (fun r => [inHand r "Bear Cub" 1 == 1, onTop r 1 == ["Opt"], yard r "He's Dead, Jim" == 1]) [.cast "Unsummon", .pick ["Bear Cub"]] ]

private def redGreen : List Test := [
  p "Ruling: Kirk with an empty hand" { hand := ["Captain James T. Kirk"] } [.cast "Captain James T. Kirk", .pick ["mode 0"]] fun r => [r.handSize 0 == 1, r.game.zone .graveyard == []],
  p "Ruling: Erica Ortegas after another land" { field := ["Erica Ortegas, Plucky Pilot"], hand := ["Forest", "Bajor"] }
    [.play "Forest", .attack ["Erica Ortegas, Plucky Pilot"], .yes, .pick ["Bajor"], .wait .main2] fun r => [onField r "Bajor" == 1, onField r "Forest" ≥ 3],
  p "Ruling: Genesis Effect without a creature" { hand := ["Genesis Effect"], theirs := ["Serra Angel"], theirHand := ["Unsummon"] }
    [.cast "Genesis Effect", .pick ["Serra Angel"], .pick ["Plains"]] (fun r => [inHand r "Serra Angel" 1 == 1, yard r "Plains" == 1, onField r "New Planet" == 1])
    [.cast "Unsummon", .pick ["Serra Angel"]],
  p "Ruling: Infinite Diversity, only one copy" { field := ["Bear Cub", "Serra Angel", "Vexing Drone"], hand := ["Infinite Diversity"], yard := ["Boltwave"] }
    [.cast "Infinite Diversity", .pick ["Boltwave"], .pick ["Boltwave"], .pick []] fun r => [r.life 1 == 17, exiled r "Boltwave" == 1],
  p "Ruling: Khaaan and another death" { hand := ["Khaaaaaaaaaaaannn!", "Hero's Downfall"], theirs := ["Serra Angel"] }
    [.cast "Khaaaaaaaaaaaannn!", .num 1, .pick ["Serra Angel"], .resolve, .cast "Hero's Downfall", .pick ["Serra Angel"]] fun r => [exiled r "Serra Angel" == 1],
  p "Ruling: Lwaxana Troi untaps in response" { field := ["Lwaxana Troi, Charming Guest", "Neelix, Moral Support", "D'Vana Tendi, Optimistic Ensign"], hand := ["Moment of Triumph"] }
    [.use "Lwaxana Troi, Charming Guest", .pick ["Neelix, Moral Support"], .use "D'Vana Tendi, Optimistic Ensign", .pick ["Lwaxana Troi, Charming Guest"], .resolve,
      .cast "Moment of Triumph", .pick ["Neelix, Moral Support"]] fun r => [r.counters "Neelix, Moral Support" .p1p1 == 1],
  cant <| p "Ruling: Quark's Treasures can't be sacrificed" { field := ["Quark, Humble Proprietor", "Goldvein Pick"], hand := ["Dahar Master"] } (nextMain ++ [.cast "Dahar Master", .yes, .pick ["Treasure"]])
    fun r => [onField r "Treasure" ≥ 2],
  p "Ruling: Red Alert! and an attack on a planeswalker" { field := ["Ajani, Caller of the Pride"], hand := ["Red Alert!"], theirs := ["Savannah Lions"] } (attacked ++ [.cast "Red Alert!"])
    (fun r => [tappedLands r == 3]) (theirAttack ["Savannah Lions attacks Ajani, Caller of the Pride"]) (withCounters "Ajani, Caller of the Pride" .loyalty 4),
  p "Ruling: Janeway explores without the creature" { field := ["Captain Kathryn Janeway"], hand := ["Bear Cub"], library := ["Forest"], theirHand := ["Unsummon"] } [.cast "Bear Cub"]
    (fun r => [inHand r "Bear Cub" == 1, inHand r "Forest" == 1]) (react "Bear Cub" "Unsummon" "Bear Cub"),
  p "Ruling: Cold-Blooded Crew stays blocked" { field := ["Cold-Blooded Crew"], hand := ["Stab"], theirs := ["Serra Angel"] }
    [.attack ["Cold-Blooded Crew"], .wait .declareBlockers, .cast "Stab", .pick ["Serra Angel"], .wait .main2] (fun r => [r.life 1 == 20, yard r "Serra Angel" == 1])
    [.block [("Serra Angel", "Cold-Blooded Crew")]],
  p "Ruling: Common Goal, only one is left" { field := ["Bear Cub", "Fire Elemental"], hand := ["Common Goal"], theirs := ["Serra Angel"], theirHand := ["Unsummon"] }
    [.cast "Common Goal", .pick ["Bear Cub", "Fire Elemental"], .pick ["Serra Angel"]] (fun r => [inHand r "Bear Cub" == 1, yard r "Serra Angel" == 1]) [.cast "Unsummon", .pick ["Bear Cub"]],
  p "Ruling: Bones and a death in the end step" { field := ["Bear Cub"], hand := ["Dr. Leonard \"Bones\" McCoy", "Stab"] }
    [.cast "Dr. Leonard \"Bones\" McCoy", .pick ["mode 1"], .pick ["Bear Cub"], .resolve, .wait .endStep, .cast "Stab", .pick ["Bear Cub"], .wait .upkeep] fun r => [yard r "Bear Cub" == 1],
  p "Ruling: Bones and the next end step" { field := ["Bear Cub"], hand := ["Dr. Leonard \"Bones\" McCoy", "Stab"] }
    [.cast "Dr. Leonard \"Bones\" McCoy", .pick ["mode 1"], .pick ["Bear Cub"], .resolve, .wait .endStep, .cast "Stab", .pick ["Bear Cub"], .wait .upkeep, .wait .endStep]
    fun r => [r.pt "Bear Cub" == some (3, 3), r.game.turn == 6],
  p "Ruling: Genesis Device without a sacrifice" { field := ["Genesis Device"], library := ["Forest"] } [.use "Genesis Device", .pick []] fun r => [landCount r == 15, yard r "Genesis Device" == 1],
  p "Ruling: Holo-Engineer and a tapped token" { field := ["Holo-Engineer"], hand := ["David and Carol Marcus, Creators"] } [.cast "David and Carol Marcus, Creators"]
    fun r => [onField r "New Planet" == 0, r.pt "Illusion" == some (3, 3), r.tapped "Illusion"],
  p "Ruling: Holo-Engineer and a token for one turn" { field := ["Holo-Engineer", "L'Rell, Fierce Visionary"] } [.wait .declareAttackers]
    fun r => [onField r "Illusion" == 1, onField r "Klingon Warrior" == 0, !r.has "Illusion" .haste],
  p "Ruling: Holo-Engineer and the end of a token" { field := ["Holo-Engineer", "L'Rell, Fierce Visionary"] } [.wait .endStep] fun r => [onField r "Illusion" == 0],
  p "Ruling: Jadzia Dax is gone" { field := ["Jadzia Dax, Living Legacy"], hand := ["Bear Cub"], theirs := ["Island"], theirHand := ["Unsummon"], noLands := true }
    (nextMain ++ [.resolve, .cast "Bear Cub"]) (fun r => [inHand r "Jadzia Dax, Living Legacy" == 1, onField r "Bear Cub" == 1])
    [.wait .main1 true, .wait .upkeep, .wait .main1, .cast "Unsummon", .pick ["Jadzia Dax, Living Legacy"]] (withCounters "Jadzia Dax, Living Legacy" .p1p1 2),
  p "Ruling: Neelix and two creatures with lifelink" { field := ["Neelix, Moral Support", "Healer's Hawk", "Healer's Hawk"] } [.attack ["Healer's Hawk", "Healer's Hawk"], .wait .main2]
    fun r => [r.counters "Neelix, Moral Support" .p1p1 == 2],
  p "Ruling: Support Mission is gone with five counters" { field := ["Support Mission"], hand := ["Bear Cub"], theirHand := ["Disenchant"] } [.cast "Bear Cub"]
    (fun r => [r.pt "Bear Cub" == some (4, 4)]) (react "Bear Cub" "Disenchant" "Support Mission") (withCounters "Support Mission" quest 5),
  p "Ruling: Support Mission is gone with four counters" { field := ["Support Mission"], hand := ["Bear Cub"], theirHand := ["Disenchant"] } [.cast "Bear Cub"]
    (fun r => [r.pt "Bear Cub" == some (3, 3)]) (react "Bear Cub" "Disenchant" "Support Mission") (withCounters "Support Mission" quest 4),
  p "Ruling: Test of Courage without the card" { hand := ["Test of Courage"], theirYard := ["Daniels, Temporal Agent"] } [.cast "Test of Courage", .pick ["mode 0"], .pick ["Daniels, Temporal Agent"]]
    (fun r => [r.life 0 == 20, r.life 1 == 22, r.count .library "Daniels, Temporal Agent" (some 1) == 1]) [.use "Daniels, Temporal Agent"],
  p "Ruling: Encounter the Unknown and a second land" { hand := ["Encounter the Unknown", "Forest"], library := ["Bajor", "Opt"] }
    [.cast "Encounter the Unknown", .pick ["mode 0"], .resolve, .play "Forest", .play "Bajor"] fun r => [landCount r == 17, r.game.turn == 7] ]

private def rest : List Test := [
  p "Ruling: The City on the Edge of Forever and Equipment" { field := ["Bear Cub", "Goldvein Pick"], hand := ["The City on the Edge of Forever"] }
    ([.use "Goldvein Pick", .pick ["Bear Cub"], .resolve, .cast "The City on the Edge of Forever"] ++ nextMain ++ nextMain ++ nextMain)
    fun r => [onField r "Goldvein Pick" == 1, r.pt "Bear Cub" == some (3, 3)],
  p "Ruling: Live Long and Prosper below 0" { field := ["Georgiou, Terran Emperor"], hand := ["Live Long and Prosper"], life := -5 } [.cast "Live Long and Prosper"] fun r => [r.life 0 == -10],
  p "Ruling: Mirror Universe Intrusion and hexproof" { hand := ["Mirror Universe Intrusion"], theirs := ["Dr. Joseph M'Benga", "Bear Cub"] } [.cast "Mirror Universe Intrusion", .yes]
    (fun r => [controls r 0 "Bear Cub" == 1, controls r 0 "Dr. Joseph M'Benga" == 1]) (fix := withCounters "Bear Cub" .p1p1 1),
  p "Ruling: Worf trains alone" { field := ["Worf, Honor-Bound Warrior", "Goldvein Pick"] } [.use "Worf, Honor-Bound Warrior", .pick ["Worf, Honor-Bound Warrior", "Goldvein Pick"]]
    fun r => [r.pt "Worf, Honor-Bound Warrior" == some (2, 2), r.tapped "Worf, Honor-Bound Warrior"],
  p "Ruling: a countered Combadge" { hand := ["Combadge"], theirHand := ["Negate"] } [.cast "Combadge"] (fun r => [onField r "Combadge" == 1, yard r "Combadge" == 1]) [.cast "Negate", .pick ["Combadge"]],
  p "Ruling: a Combadge that nobody created" { field := ["Holo-Engineer"], hand := ["Combadge"] } [.cast "Combadge"] fun r => [onField r "Combadge" == 2, onField r "Illusion" == 0],
  p "Ruling: Engineered Explosives and colorless mana" { field := ["Forest", "Gaseous Anomaly"], hand := ["Engineered Explosives"], noLands := true } [.cast "Engineered Explosives", .num 2]
    fun r => [r.counters "Engineered Explosives" charge == 1],
  p "Ruling: Spatial Anomaly without its target" { field := ["Spatial Anomaly"], theirs := ["Bear Cub"], theirHand := ["Unsummon"] } [.use "Spatial Anomaly", .pick ["Bear Cub"]]
    (fun r => [inHand r "Bear Cub" 1 == 1, onField r "New Planet" == 0, yard r "Spatial Anomaly" == 1]) [.cast "Unsummon", .pick ["Bear Cub"]],
  p "Ruling: All Good Things... and what's still exiled" { hand := ["All Good Things...", "Bear Cub", "Savannah Lions", "Opt"] }
    ([.cast "All Good Things...", .pick ["Bear Cub"]] ++ nextMain ++ [.pick ["Savannah Lions"]] ++ nextMain ++ [.pick ["Wastes"]] ++ nextMain)
    fun r => [r.life 0 == 20, yard r "All Good Things..." == 1] ]

def rulings : List Test := white ++ blueBlack ++ redGreen ++ rest

end MTG.Test.TRK
