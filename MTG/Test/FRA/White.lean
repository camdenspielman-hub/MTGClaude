import MTG.Test.LorwynRulings

/-! # Scenarios for Reality Fracture: white cards -/

namespace MTG.Test.FRA
open MTG.Cards

/-- There is one Jace token, with this many loyalty counters. -/
private def jaceHas (r : Result) (n : Nat) : Bool := onField r "Jace" == 1 && r.counters "Jace" .loyalty == n
private def loyal (n : String) (k : Nat) : Game → Game := withCounters n .loyalty k
private def gain2 (n : String) : List Say := [.cast "Moment of Triumph", .pick [n], .resolve]

private def common : List Test := [
  p "Academic Ascent" { field := ["Bear Cub"], hand := ["Academic Ascent"] } [.cast "Academic Ascent", .pick ["Bear Cub"]]
    fun r => [r.pt "Bear Cub" == some (4, 4), r.has "Bear Cub" .flying, jaceHas r 2],
  p "Academic Ascent twice" { field := ["Bear Cub"], hand := ["Academic Ascent", "Academic Ascent"] }
    [.cast "Academic Ascent", .pick ["Bear Cub"], .resolve, .cast "Academic Ascent", .pick ["Bear Cub"]]
    fun r => [r.pt "Bear Cub" == some (6, 6), jaceHas r 4],
  p "Blossom-Blessed Angel and Seed Suture" { hand := ["Blossom-Blessed Angel"] }
    [.cast "Blossom-Blessed Angel", .resolve, .cast "Seed Suture", .pick ["Blossom-Blessed Angel"]]
    fun r => [r.pt "Blossom-Blessed Angel" == some (3, 5), r.has "Blossom-Blessed Angel" .flying, r.has "Blossom-Blessed Angel" .vigilance,
      r.life 0 == 21, tappedLands r == 5, exiled r "Blossom-Blessed Angel" == 0],
  p "Campus Crier" { yard := ["Campus Crier"] } [.use "Campus Crier"] fun r => [exiled r "Campus Crier" == 1, jaceHas r 2],
  p "Enlightened Confidant" { field := ["Enlightened Confidant"], library := ["Bear Cub"] }
    [.attack ["Enlightened Confidant"], .wait .endStep, .pick ["Bear Cub"]] fun r => [r.life 0 == 22, inHand r "Bear Cub" == 1],
  p "Enlightened Confidant, too expensive" { field := ["Enlightened Confidant"], library := ["Dazzling Angel"] }
    [.attack ["Enlightened Confidant"], .wait .endStep, .pick ["Dazzling Angel"]] fun r => [r.life 0 == 22, yard r "Dazzling Angel" == 1],
  p "Enlightened Confidant without life" { field := ["Enlightened Confidant"], library := ["Bear Cub"] }
    [.wait .endStep, .wait .upkeep] fun r => [r.asked.isEmpty, onTop r 1 == ["Bear Cub"]],
  p "Fateshaper Aspirant returns a card" { hand := ["Fateshaper Aspirant"], yard := ["Bear Cub", "Giada, Font of Hope"] }
    [.cast "Fateshaper Aspirant", .pick ["mode 0"], .pick ["Giada, Font of Hope"]] fun r => [inHand r "Giada, Font of Hope" == 1, yard r "Bear Cub" == 1],
  p "Fateshaper Aspirant improves a creature" { field := ["Bear Cub"], hand := ["Fateshaper Aspirant"] }
    [.cast "Fateshaper Aspirant", .pick ["mode 1"], .pick ["Bear Cub"]]
    fun r => [r.counters "Bear Cub" .p1p1 == 1, r.has "Bear Cub" .vigilance, r.has "Bear Cub" .indestructible],
  p "Flickering Hound" { field := ["Flickering Hound", "Helpful Hunter"], hand := ["Bear Cub"] }
    [.cast "Bear Cub", .pick ["Helpful Hunter"]] fun r => [onField r "Helpful Hunter" == 1, onField r "Bear Cub" == 1, r.handSize 0 == 1],
  p "Flickering Hound, nothing chosen" { field := ["Flickering Hound", "Helpful Hunter"], hand := ["Bear Cub"] }
    [.cast "Bear Cub", .pick []] fun r => [onField r "Bear Cub" == 1, r.handSize 0 == 0],
  p "Flickering Hound and a noncreature spell" { field := ["Flickering Hound", "Helpful Hunter"], hand := ["Quick Study"] }
    [.cast "Quick Study"] fun r => [r.asked.isEmpty, r.handSize 0 == 2],
  p "Generous Revival" { hand := ["Generous Revival"], yard := ["Bear Cub", "Serra Angel"] }
    [.cast "Generous Revival", .pick ["Bear Cub"]] fun r => [r.pt "Bear Cub" == some (3, 3), yard r "Generous Revival" == 1],
  { p "Generous Revival, too expensive" { hand := ["Generous Revival"], yard := ["Serra Angel"] }
      [.cast "Generous Revival"] fun r => [yard r "Serra Angel" == 1] with unfinished := true },
  p "Generous Revival from the graveyard" { yard := ["Generous Revival", "Bear Cub"] }
    [.cast "Generous Revival", .pick ["Bear Cub"]] fun r => [r.pt "Bear Cub" == some (3, 3), exiled r "Generous Revival" == 1, tappedLands r == 5],
  p "Germinate Recruits" { field := ["Bear Cub"], hand := ["Moment of Triumph", "Germinate Recruits"] }
    (gain2 "Bear Cub" ++ [.cast "Germinate Recruits"]) fun r => [onField r "Cadet" == 2, r.pt "Cadet" == some (2, 2)],
  p "Germinate Recruits without life" { hand := ["Germinate Recruits"] } [.cast "Germinate Recruits"] fun r => [onField r "Cadet" == 0],
  p "Graft Surgeon" { field := ["Bear Cub"], hand := ["Graft Surgeon", "Hero's Downfall"] }
    [.cast "Graft Surgeon", .resolve, .cast "Hero's Downfall", .pick ["Graft Surgeon"], .pick ["Bear Cub"]]
    fun r => [r.pt "Bear Cub" == some (3, 3), yard r "Graft Surgeon" == 1],
  p "Guiding Hydra" { field := ["Bear Cub", "Savannah Lions"], hand := ["Guiding Hydra"], theirs := ["Swab Goblin"] }
    [.cast "Guiding Hydra", .num 2, .wait .beginCombat, .yes, .wait .main2]
    fun r => [r.pt "Guiding Hydra" == some (2, 1), r.pt "Bear Cub" == some (3, 3), r.pt "Savannah Lions" == some (3, 2), r.pt "Swab Goblin" == some (2, 2)],
  p "Guiding Hydra keeps its counter" { field := ["Bear Cub"], hand := ["Guiding Hydra"] }
    [.cast "Guiding Hydra", .num 2, .wait .beginCombat, .no, .wait .main2]
    fun r => [r.pt "Guiding Hydra" == some (3, 2), r.pt "Bear Cub" == some (2, 2)],
  p "Guiding Hydra for 0" { hand := ["Guiding Hydra"] } [.cast "Guiding Hydra", .num 0] fun r => [yard r "Guiding Hydra" == 1],
  p "Hexhaven Battalion" { hand := ["Hexhaven Battalion"] } [.cast "Hexhaven Battalion"] fun r => [onField r "Cadet" == 3, jaceHas r 2],
  p "Hexhaven Battalion, cycled" { hand := ["Hexhaven Battalion"], library := ["Bear Cub", "Forest"] }
    [.use "Hexhaven Battalion", .pick ["Forest"]] fun r => [inHand r "Forest" == 1, yard r "Hexhaven Battalion" == 1, tappedLands r == 2]]

private def uncommon : List Test := [
  p "Kindred Judgment" { field := ["Bear Cub"], hand := ["Kindred Judgment"], theirs := ["Savannah Lions", "Serra Angel"] }
    [.cast "Kindred Judgment", .pick ["Cat"]] fun r => [yard r "Bear Cub" == 1, yard r "Serra Angel" == 1, onField r "Savannah Lions" == 1],
  p "Loyal Tutor" { hand := ["Loyal Tutor"], library := ["Opt", "Ajani, Caller of the Pride"] }
    [.cast "Loyal Tutor", .pick ["Ajani, Caller of the Pride"]] fun r => [onTop r 1 == ["Ajani, Caller of the Pride"], inLibrary r "Opt" == 1],
  p "Memory Trap" { hand := ["Memory Trap"], theirs := ["Serra Angel"] } [.cast "Memory Trap", .pick ["Serra Angel"]] fun r => [exiled r "Serra Angel" == 1],
  p "Memory Trap leaves" { hand := ["Memory Trap", "Disenchant"], theirs := ["Serra Angel"] }
    [.cast "Memory Trap", .pick ["Serra Angel"], .resolve, .cast "Disenchant", .pick ["Memory Trap"]]
    fun r => [r.count .battlefield "Serra Angel" (some 1) == 1, yard r "Memory Trap" == 1],
  p "Predictive Preparations" { field := ["Bear Cub", "Savannah Lions"], hand := ["Predictive Preparations"] }
    [.cast "Predictive Preparations", .pick ["Bear Cub", "Savannah Lions"]] fun r => [r.pt "Bear Cub" == some (3, 3), r.pt "Savannah Lions" == some (3, 2)],
  p "Predictive Preparations from the graveyard, one target" { field := ["Bear Cub", "Savannah Lions"], yard := ["Predictive Preparations"] }
    [.cast "Predictive Preparations", .pick ["Bear Cub"]]
    fun r => [r.pt "Bear Cub" == some (3, 3), r.pt "Savannah Lions" == some (2, 1), exiled r "Predictive Preparations" == 1, tappedLands r == 4],
  p "Prophesied End" { hand := ["Prophesied End"], theirs := ["Serra Angel"] } [.cast "Prophesied End", .pick ["Serra Angel"]]
    fun r => [yard r "Serra Angel" == 1, r.handSize 1 == 1],
  p "Prophesied End on an attacker" { field := ["Bear Cub"], hand := ["Prophesied End"] }
    [.attack ["Bear Cub"], .wait .declareAttackers, .cast "Prophesied End", .pick ["Bear Cub"]] fun r => [yard r "Bear Cub" == 1, r.handSize 0 == 0],
  p "Refute Destiny" { hand := ["Refute Destiny"], library := ["Opt"], theirs := ["Bear Cub", "Serra Angel"] }
    [.cast "Refute Destiny", .pick ["Bear Cub"], .pick ["Opt"]] fun r => [exiled r "Bear Cub" == 1, yard r "Opt" == 1],
  { p "Refute Destiny needs green or blue" { hand := ["Refute Destiny"], theirs := ["Serra Angel"] } [.cast "Refute Destiny"]
      fun r => [onField r "Serra Angel" == 1] with unfinished := true },
  p "Repurposed Enforcer" { field := ["Repurposed Enforcer", "Bear Cub"], theirs := ["Serra Angel"] }
    [.attack ["Repurposed Enforcer"], .wait .endCombat] fun r => [jaceHas r 2, r.life 1 == 17],
  p "Return to the Light Realms" { hand := ["Return to the Light Realms"], yard := ["Bear Cub", "Phyrexian Arena", "Forest", "Opt"] }
    [.cast "Return to the Light Realms"]
    fun r => [onField r "Bear Cub" == 1, onField r "Phyrexian Arena" == 1, yard r "Forest" == 1, yard r "Opt" == 1],
  p "Shatterwing Pegasus" { field := ["Shatterwing Pegasus", "Bear Cub"], theirs := ["Swab Goblin"] } [.use "Shatterwing Pegasus"]
    fun r => [r.pt "Shatterwing Pegasus" == some (3, 4), r.has "Shatterwing Pegasus" .flying, r.pt "Bear Cub" == some (3, 3), r.pt "Swab Goblin" == some (2, 2)],
  p "Surgical Precision destroys" { hand := ["Surgical Precision"], theirs := ["Bear Cub", "Serra Angel"] }
    [.cast "Surgical Precision", .pick ["mode 0"], .pick ["Serra Angel"]] fun r => [yard r "Serra Angel" == 1, r.life 0 == 21],
  p "Surgical Precision draws" { hand := ["Surgical Precision"] } [.cast "Surgical Precision", .pick ["mode 1"]]
    fun r => [r.handSize 0 == 1, r.life 0 == 22],
  p "Unflinching Hortimancer" { field := ["Unflinching Hortimancer", "Bear Cub"], hand := ["Moment of Triumph"] } (gain2 "Bear Cub")
    fun r => [r.pt "Unflinching Hortimancer" == some (3, 2)],
  p "Unflinching Hortimancer, ward" { field := ["Unflinching Hortimancer"], theirHand := ["Hero's Downfall"] } []
    (fun r => [onField r "Unflinching Hortimancer" == 1, yard r "Hero's Downfall" == 1, tappedLands r 1 == 3])
    [.cast "Hero's Downfall", .pick ["Unflinching Hortimancer"], .no],
  p "Unflinching Hortimancer, ward is paid" { field := ["Unflinching Hortimancer"], theirHand := ["Hero's Downfall"] } []
    (fun r => [yard r "Unflinching Hortimancer" == 1, tappedLands r 1 == 4]) [.cast "Hero's Downfall", .pick ["Unflinching Hortimancer"], .yes],
  p "Your Fate Ends Here" { hand := ["Your Fate Ends Here"], library := ["Opt"], theirs := ["Bear Cub", "Serra Angel"] }
    [.cast "Your Fate Ends Here", .pick ["Serra Angel"], .pick ["Opt"]] fun r => [yard r "Serra Angel" == 1, yard r "Opt" == 1],
  { p "Your Fate Ends Here, too small" { hand := ["Your Fate Ends Here"], theirs := ["Bear Cub"] } [.cast "Your Fate Ends Here"]
      fun r => [onField r "Bear Cub" == 1] with unfinished := true }]

private def legends : List Test := [
  p "Ajani Resolute, 0" { field := ["Ajani Resolute"] } [.use "Ajani Resolute" 0]
    (fun r => [r.life 0 == 21, r.counters "Ajani Resolute" .loyalty == 3]) (fix := withCounters "Ajani Resolute" .loyalty 2),
  p "Ajani Resolute, −4" { field := ["Ajani Resolute", "Bear Cub"], hand := ["Moment of Triumph"] } ([.use "Ajani Resolute" 1, .resolve] ++ gain2 "Bear Cub")
    (fun r => [r.pt "Ajani's Pridemate" == some (3, 3), r.counters "Ajani Resolute" .loyalty == 2]) (fix := withCounters "Ajani Resolute" .loyalty 5),
  p "Ajani Resolute, −10" { field := ["Ajani Resolute", "Bear Cub"], theirs := ["Swab Goblin"] } [.use "Ajani Resolute" 2]
    (fun r => [r.pt "Bear Cub" == some (4, 4), r.pt "Swab Goblin" == some (2, 2), yard r "Ajani Resolute" == 1])
    (fix := withCounters "Ajani Resolute" .loyalty 10),
  p "Danitha, Sword of Hope, once each turn" { field := ["Danitha, Sword of Hope", "Bear Cub"], hand := ["Giant Growth", "Giant Growth"] }
    [.cast "Giant Growth", .pick ["Bear Cub"], .resolve, .cast "Giant Growth", .pick ["Bear Cub"]]
    fun r => [r.handSize 0 == 1, r.pt "Bear Cub" == some (8, 8), r.has "Danitha, Sword of Hope" .firstStrike],
  p "Danitha, Sword of Hope and an Equipment" { field := ["Danitha, Sword of Hope"], hand := ["Fireshrieker"] } [.cast "Fireshrieker"]
    fun r => [r.handSize 0 == 1],
  p "Danitha, Sword of Hope and other targets" { field := ["Danitha, Sword of Hope"], hand := ["Stab", "Macabre Waltz", "Opt"], yard := ["Bear Cub"], theirs := ["Swab Goblin"] }
    [.cast "Stab", .pick ["Swab Goblin"], .resolve, .cast "Macabre Waltz", .pick ["Bear Cub"], .pick ["Opt"], .wait .main2]
    fun r => [r.handSize 0 == 1, inHand r "Bear Cub" == 1],
  p "Ghalta the Immovable" { field := ["Aegis Turtle"], hand := ["Ghalta the Immovable"], theirs := ["Serra Angel"] }
    [.cast "Ghalta the Immovable", .resolve, .attack ["Aegis Turtle"], .wait .endCombat] fun r => [tappedLands r == 4, r.life 1 == 15],
  p "Ghalta the Immovable and defender" { field := ["Ghalta the Immovable", "Crystal Barricade", "Serra Angel"] }
    [.attack ["Ghalta the Immovable", "Crystal Barricade", "Serra Angel"], .wait .endCombat] fun r => [r.has "Crystal Barricade" .defender, r.life 1 == 5],
  p "Gideon's Memorial" { field := ["Gideon's Memorial", "Bear Cub"], hand := ["Dragon Fodder"] } [.cast "Dragon Fodder"]
    fun r => [r.pt "Goblin" == some (2, 1), r.has "Goblin" .vigilance, r.pt "Bear Cub" == some (2, 2), !r.has "Bear Cub" .vigilance],
  p "Gideon's Memorial pays for a planeswalker" { field := ["Gideon's Memorial", "Plains", "Forest"], hand := ["Ajani, Caller of the Pride"], noLands := true }
    [.cast "Ajani, Caller of the Pride"] fun r => [onField r "Ajani, Caller of the Pride" == 1, r.tapped "Gideon's Memorial"],
  p "Gideon's Memorial doesn't pay for a creature" { field := ["Gideon's Memorial", "Forest"], hand := ["Bear Cub"], noLands := true }
    [.cast "Bear Cub", .wait .main2] fun r => [inHand r "Bear Cub" == 1, !r.tapped "Gideon's Memorial"],
  p "Gideon's Memorial from hand" { field := ["Bear Cub"], hand := ["Gideon's Memorial"], theirs := ["Serra Angel"] }
    [.attack ["Bear Cub"], .wait .declareBlockers, .use "Gideon's Memorial", .pick ["Serra Angel"]]
    (fun r => [yard r "Serra Angel" == 1, yard r "Gideon's Memorial" == 1, onField r "Bear Cub" == 1]) [.block [("Serra Angel", "Bear Cub")]],
  p "Koth of the Homestead, a Plains" { field := ["Koth of the Homestead", "Bear Cub"], hand := ["Plains"] } [.play "Plains", .pick ["Bear Cub"]]
    fun r => [r.life 0 == 21, r.pt "Bear Cub" == some (3, 3)],
  p "Koth of the Homestead, a Forest" { field := ["Koth of the Homestead", "Bear Cub"], hand := ["Forest"] } [.play "Forest"]
    fun r => [r.life 0 == 21, r.asked.isEmpty],
  p "Liliana the Faultless" { field := ["Liliana the Faultless"], hand := ["Bear Cub", "Academic Ascent"] }
    [.cast "Bear Cub", .resolve, .cast "Academic Ascent", .pick ["Bear Cub"]] fun r => [r.life 0 == 22],
  p "Liliana the Faultless protects" { field := ["Liliana the Faultless", "Bear Cub"], hand := ["Opt"] } [.use "Liliana the Faultless", .pick ["Bear Cub"]]
    fun r => [r.has "Bear Cub" .hexproof, yard r "Opt" == 1, r.tapped "Liliana the Faultless", tappedLands r == 1],
  p "Lyra, Archangel of Dawn" { field := ["Lyra, Archangel of Dawn", "Serra Angel", "Bear Cub"], hand := ["Moment of Triumph"] } (gain2 "Bear Cub")
    fun r => [r.pt "Lyra, Archangel of Dawn" == some (4, 4), r.pt "Serra Angel" == some (5, 5), r.counters "Bear Cub" .p1p1 == 0,
      r.has "Lyra, Archangel of Dawn" .flying],
  p "Rescue Girl, First Responder" { field := ["Rescue Girl, First Responder", "Bear Cub"] } [.use "Rescue Girl, First Responder", .pick ["Bear Cub"]]
    fun r => [inHand r "Bear Cub" == 1, r.tapped "Rescue Girl, First Responder"],
  p "Rescue Girl, First Responder rests in other turns" { field := ["Rescue Girl, First Responder", "Bear Cub"] }
    (theirMain ++ [.use "Rescue Girl, First Responder", .pick ["Bear Cub"]]) fun r => [inHand r "Bear Cub" == 1, r.game.turn == 7],
  p "Saheeli, Consul of Oversight" { field := ["Saheeli, Consul of Oversight"], hand := ["Opt", "Opt"] } [.cast "Opt", .resolve, .cast "Opt"]
    fun r => [onField r "Thopter" == 1, r.pt "Thopter" == some (1, 1), r.has "Thopter" .flying, r.has "Saheeli, Consul of Oversight" .flying],
  p "Teyo, Lightshield Expert and a creature" { field := ["Bear Cub"], hand := ["Teyo, Lightshield Expert"] }
    [.wait .beginCombat, .cast "Teyo, Lightshield Expert", .pick ["Bear Cub"]] fun r => [r.pt "Bear Cub" == some (3, 3), r.has "Bear Cub" .hexproof],
  p "Teyo, Lightshield Expert and a planeswalker" { field := ["Ajani Resolute"], hand := ["Teyo, Lightshield Expert"] }
    [.cast "Teyo, Lightshield Expert", .pick ["Ajani Resolute"]]
    (fun r => [r.counters "Ajani Resolute" .loyalty == 3, r.counters "Ajani Resolute" .p1p1 == 0, r.has "Ajani Resolute" .hexproof])
    (fix := withCounters "Ajani Resolute" .loyalty 2),
  p "Thalia, the Survivor" { field := ["Thalia, the Survivor"], theirHand := ["Opt"] } [.attack ["Thalia, the Survivor"], .wait .endCombat]
    (fun r => [r.life 0 == 23, tappedLands r 1 == 2]) [.cast "Opt"],
  p "Thalia, the Survivor and creature spells" { field := ["Thalia, the Survivor"], hand := ["Opt"], theirHand := ["Spectral Sailor"] } [.cast "Opt"]
    (fun r => [tappedLands r 1 == 1, tappedLands r == 1]) [.cast "Spectral Sailor"],
  p "Tomik, Orzhov Lawmage" { field := ["Tomik, Orzhov Lawmage"], hand := ["Academic Ascent", "Academic Ascent"], theirs := ["Bear Cub", "Swab Goblin"] }
    [.cast "Academic Ascent", .pick ["Bear Cub"], .resolve, .cast "Academic Ascent", .pick ["Bear Cub"], .resolve, .wait .upkeep, .wait .endCombat]
    (fun r => [jaceHas r 2, r.life 0 == 18])
    [.attack ["Bear Cub attacks Jace", "Swab Goblin attacks Jace"], .attack ["Bear Cub attacks Jace", "Swab Goblin"]],
  p "Tomik, Orzhov Lawmage helps a creature fly" { field := ["Tomik, Orzhov Lawmage", "Bear Cub", "Savannah Lions"] }
    [.use "Tomik, Orzhov Lawmage", .pick ["Bear Cub"]] (fun r => [r.has "Bear Cub" .flying]) (fix := withCounters "Bear Cub" .p1p1 1),
  p "Way of the Healer" { hand := ["Way of the Healer"], library := ["Opt"] } [.cast "Way of the Healer", .resolve, .use "Jace" 2, .pick ["Opt"]]
    fun r => [jaceHas r 3, onField r "Cadet" == 1, yard r "Opt" == 1],
  p "Way of the Mentor" { field := ["Bear Cub"], hand := ["Way of the Mentor", "Moment of Triumph"] } ([.cast "Way of the Mentor", .resolve] ++ gain2 "Bear Cub")
    fun r => [jaceHas r 6],
  p "Yoshimaru, Beloved Companion" { field := ["Yoshimaru, Beloved Companion", "Bear Cub"], hand := ["Predictive Preparations"], theirs := ["Swab Goblin"] }
    [.cast "Predictive Preparations", .pick ["Bear Cub", "Swab Goblin"], .resolve, .use "Yoshimaru, Beloved Companion", .pick ["Yoshimaru, Beloved Companion"]]
    fun r => [r.pt "Bear Cub" == some (4, 4), r.pt "Swab Goblin" == some (3, 3), r.pt "Yoshimaru, Beloved Companion" == some (4, 4)],
  p "Yuriko, Blade of the Mighty" { field := ["Yuriko, Blade of the Mighty", "Bear Cub"], theirHand := ["Stab"] } [.attack ["Bear Cub"], .wait .main2]
    (fun r => [r.life 1 == 16, yard r "Bear Cub" == 1]) [.wait .declareAttackers, .cast "Stab", .pick ["Bear Cub"]],
  p "Yuriko, Blade of the Mighty and two attackers" { field := ["Yuriko, Blade of the Mighty", "Bear Cub"] }
    [.attack ["Bear Cub", "Yuriko, Blade of the Mighty"], .wait .main2] fun r => [r.life 1 == 16]]

/-- What the official rulings say about these cards. -/
private def rulings : List Test := [
  -- the last part looks at the life gained by then, also life gained in response
  p "Ruling: Enlightened Confidant counts life gained while its ability waits" { field := ["Enlightened Confidant"], hand := ["Moment of Triumph", "Moment of Triumph"], library := ["Rampart Hunter"] }
    [.cast "Moment of Triumph", .pick ["Enlightened Confidant"], .resolve, .wait .endStep, .cast "Moment of Triumph", .pick ["Enlightened Confidant"], .pick ["Rampart Hunter"], .wait .upkeep]
    fun r => [inHand r "Rampart Hunter" == 1, r.life 0 == 24],
  p "Ruling: Enlightened Confidant takes X as 0" { field := ["Enlightened Confidant"], hand := ["Moment of Triumph"], library := ["Fblthp, Knows the Way"] }
    [.cast "Moment of Triumph", .pick ["Enlightened Confidant"], .resolve, .wait .endStep, .pick ["Fblthp, Knows the Way"], .wait .upkeep]
    fun r => [inHand r "Fblthp, Knows the Way" == 1],
  -- life lost isn't subtracted
  p "Ruling: Germinate Recruits ignores lost life" { field := ["Bear Cub"], hand := ["Moment of Triumph", "Cast Away Doubt", "Germinate Recruits"] }
    [.cast "Moment of Triumph", .pick ["Bear Cub"], .resolve, .cast "Cast Away Doubt", .resolve, .cast "Germinate Recruits"]
    fun r => [onField r "Cadet" == 2, r.life 0 == 20],
  -- it dies with one +1/+1 and five −1/−1 counters and hands over that many of each; on the new creature they cancel in pairs (704.5q)
  p "Ruling: Graft Surgeon passes −1/−1 counters on too" { field := ["Graft Surgeon", "Quilled Greatwurm"], theirHand := ["Hapatra, the Desert Fang"], theirYard := ["Serra Angel"] }
    [.wait .upkeep, .pick ["Quilled Greatwurm"]]
    (fun r => [yard r "Graft Surgeon" == 1, r.counters "Quilled Greatwurm" .m1m1 == 4, r.counters "Quilled Greatwurm" .p1p1 == 0])
    (theirMain ++ [.cast "Hapatra, the Desert Fang", .pick ["Graft Surgeon"]]) (withCounters "Graft Surgeon" .p1p1 1),
  -- damage and life gain are simultaneous, so the counter comes too late
  p "Ruling: Unflinching Hortimancer isn't saved by lifelink" { field := ["Unflinching Hortimancer", "Healer's Hawk"], theirs := ["Savannah Lions"] }
    [.attack ["Unflinching Hortimancer", "Healer's Hawk"], .wait .main2] (fun r => [yard r "Unflinching Hortimancer" == 1, r.life 0 == 21])
    [.block [("Savannah Lions", "Unflinching Hortimancer")]],
  p "Ruling: Unflinching Hortimancer and two creatures with lifelink" { field := ["Unflinching Hortimancer", "Healer's Hawk", "Healer's Hawk"] }
    [.attack ["Healer's Hawk", "Healer's Hawk"], .wait .main2] fun r => [r.counters "Unflinching Hortimancer" .p1p1 == 2, r.life 0 == 22],
  p "Ruling: Lyra, Archangel of Dawn and two creatures with lifelink" { field := ["Lyra, Archangel of Dawn", "Healer's Hawk", "Healer's Hawk"] }
    [.attack ["Healer's Hawk", "Healer's Hawk"], .wait .main2] fun r => [r.pt "Lyra, Archangel of Dawn" == some (5, 5)],
  p "Ruling: Ajani Resolute and two creatures with lifelink" { field := ["Ajani Resolute", "Healer's Hawk", "Healer's Hawk"] }
    [.attack ["Healer's Hawk", "Healer's Hawk"], .wait .main2] (fun r => [r.counters "Ajani Resolute" .loyalty == 4]) (fix := loyal "Ajani Resolute" 2),
  p "Ruling: Ghalta the Immovable always costs one white" { field := ["Yargle, Goliath of Otaria", "Plains"], hand := ["Ghalta the Immovable"], noLands := true }
    [.cast "Ghalta the Immovable"] fun r => [onField r "Ghalta the Immovable" == 1, tappedLands r == 1],
  -- only combat damage uses toughness; the power itself is still 0
  p "Ruling: Ghalta the Immovable doesn't change power" { field := ["Ghalta the Immovable"], hand := ["Compel Brutality"], theirs := ["Savannah Lions"] }
    [.cast "Compel Brutality", .pick ["mode 0"], .pick ["Ghalta the Immovable"], .pick ["Savannah Lions"]]
    fun r => [onField r "Savannah Lions" == 1, damageOn r "Savannah Lions" == [0]],
  p "Ruling: Thalia, the Survivor raises a flashback cost" { yard := ["Generous Revival", "Bear Cub"], theirs := ["Thalia, the Survivor"] }
    [.cast "Generous Revival", .pick ["Bear Cub"]] fun r => [onField r "Bear Cub" == 1, tappedLands r == 6],
  p "Ruling: a countered flashback spell is exiled" { yard := ["Generous Revival", "Bear Cub"], theirHand := ["Countersculpt"] }
    [.cast "Generous Revival", .pick ["Bear Cub"]] (fun r => [exiled r "Generous Revival" == 1, yard r "Bear Cub" == 1])
    [.cast "Countersculpt", .pick ["mode 1"], .pick ["Generous Revival"]],
  p "Ruling: no empowering when every target is gone" { field := ["Bear Cub"], hand := ["Academic Ascent"], theirHand := ["Unsummon"] }
    [.cast "Academic Ascent", .pick ["Bear Cub"]] (fun r => [onField r "Jace" == 0, yard r "Academic Ascent" == 1]) [.cast "Unsummon", .pick ["Bear Cub"]],
  -- counters that a creature enters with are put on it too (122.6)
  p "Ruling: Yoshimaru, Beloved Companion and a creature that enters with a counter" { field := ["Yoshimaru, Beloved Companion"], hand := ["Graft Surgeon", "Guiding Hydra"] }
    [.cast "Graft Surgeon", .resolve, .cast "Guiding Hydra", .num 0] fun r => [r.counters "Graft Surgeon" .p1p1 == 2, yard r "Guiding Hydra" == 1],
  -- a card isn't a token, so a new Jace token gets the counters
  p "Ruling: empowering passes over Jace cards" { field := ["Bear Cub", "Jace, Reality Sculptor"], hand := ["Academic Ascent"] }
    [.cast "Academic Ascent", .pick ["Bear Cub"]] (fun r => [jaceHas r 2, r.counters "Jace, Reality Sculptor" .loyalty == 5]) (fix := loyal "Jace, Reality Sculptor" 5),
  -- a token copy of a Jace is a Jace token; the land keeps both of them around
  p "Ruling: empowering a token copy of another Jace" { field := ["Bear Cub", "Jace, Reality Sculptor", "Extravagant Replication", "Hall of Echoes"], hand := ["Academic Ascent"] }
    [.wait .upkeep, .wait .upkeep true, .pick ["Jace, Reality Sculptor"], .use "Hall of Echoes", .pick ["Bear Cub"], .resolve, .cast "Academic Ascent", .pick ["Bear Cub"]]
    (fun r => [onField r "Jace" == 0, ((r.named .battlefield "Jace, Reality Sculptor").map fun o => (r.game.obj o).counter .loyalty).mergeSort == [5, 7]])
    (fix := loyal "Jace, Reality Sculptor" 5)]

def white : List Test := common ++ uncommon ++ legends ++ rulings

end MTG.Test.FRA
