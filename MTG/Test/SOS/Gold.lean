import MTG.Test.SOS.White

/-! # Scenarios for Secrets of Strixhaven: gold -/

namespace MTG.Test.SOS
open MTG.Cards

private def yardSize (r : Result) (p : PlayerId) : Nat := (r.game.player p).graveyard.length

private def gold1 : List Test := [
  p "Abigale, Poet Laureate" { field := ["Abigale, Poet Laureate"], hand := ["Bear Cub"] } [.cast "Bear Cub", .resolve, .cast "Heroic Stanza", .pick ["Bear Cub"]]
    fun r => [r.pt "Bear Cub" == some (3, 3), r.has "Abigale, Poet Laureate" .flying, exiled r "Heroic Stanza" == 0],
  p "Abigale, Poet Laureate and a noncreature spell" { field := ["Abigale, Poet Laureate"], hand := ["Opt"] } [.cast "Opt"] fun r => [exiled r "Heroic Stanza" == 0],
  p "Abstract Paintmage" { field := ["Abstract Paintmage"], hand := ["Vibrant Outburst"], noLands := true }
    (nextMain ++ [.resolve, .cast "Vibrant Outburst", .pick ["player 1"], .pick []]) fun r => [r.life 1 == 17],
  p "Abstract Paintmage's mana isn't for creatures" { field := ["Abstract Paintmage"], hand := ["Cuboid Colony", "Swab Goblin"], noLands := true }
    (nextMain ++ [.resolve, .cast "Swab Goblin", .wait .beginCombat]) fun r => [onField r "Swab Goblin" == 0, inHand r "Swab Goblin" == 1],
  p "Applied Geometry" { hand := ["Applied Geometry"], field := ["Goldvein Pick"], theirs := ["Bear Cub"] } [.cast "Applied Geometry", .pick ["Bear Cub", "Goldvein Pick"]]
    fun r => [onField r "Goldvein Pick" == 2, ((r.named .battlefield "Goldvein Pick").filter fun o => let ch := r.game.env.chars o
      ch.power == some 6 && ch.toughness == some 6 && ch.isCreature && ch.hasType .artifact && ch.hasSubtype (.creature .fractal)).length == 1],
  p "Ark of Hunger" { field := ["Ark of Hunger"], library := ["Opt", "Forest"] } [.use "Ark of Hunger", .resolve, .cast "Opt", .pick []]
    fun r => [r.life 1 == 19, r.life 0 == 21, yard r "Opt" == 1, inHand r "Forest" == 1],
  p "Ark of Hunger and a land" { field := ["Ark of Hunger"], library := ["Forest"] } [.use "Ark of Hunger", .resolve, .play "Forest"]
    fun r => [r.life 1 == 19, r.life 0 == 21, landCount r == 16],
  p "Aziza, Mage Tower Captain" { field := ["Aziza, Mage Tower Captain", "Bear Cub", "Savannah Lions"], hand := ["Burst Lightning"], theirs := ["Swab Goblin"] }
    [.cast "Burst Lightning", .no, .pick ["player 1"], .yes, .pick ["Aziza, Mage Tower Captain", "Bear Cub", "Savannah Lions"], .pick ["Swab Goblin"]]
    fun r => [r.life 1 == 18, yard r "Swab Goblin" == 1, r.tapped "Aziza, Mage Tower Captain", r.tapped "Bear Cub"],
  p "Aziza, Mage Tower Captain with two creatures" { field := ["Aziza, Mage Tower Captain", "Bear Cub"], hand := ["Boltwave"] } [.cast "Boltwave", .yes]
    fun r => [r.life 1 == 17, !r.tapped "Bear Cub"],
  p "Berta, Wise Extrapolator" { field := ["Berta, Wise Extrapolator"], hand := ["Bear Cub"] } [.cast "Bear Cub", .resolve, .use "Berta, Wise Extrapolator", .num 4]
    fun r => [r.pt "Berta, Wise Extrapolator" == some (2, 5), r.pt "Fractal" == some (4, 4), tappedLands r == 5, r.tapped "Berta, Wise Extrapolator"],
  p "Blech, Loafing Pest" { field := ["Blech, Loafing Pest", "Teacher's Pest", "Bear Cub"], hand := ["Moment of Triumph"], theirs := ["Pest Mascot"] }
    [.cast "Moment of Triumph", .pick ["Bear Cub"]]
    fun r => [r.pt "Blech, Loafing Pest" == some (4, 5), r.pt "Teacher's Pest" == some (2, 2), r.pt "Bear Cub" == some (4, 4), r.pt "Pest Mascot" == some (2, 3)],
  p "Bogwater Lumaret" { hand := ["Bogwater Lumaret", "Bear Cub"], theirHand := ["Resolute Reinforcements"] } [.cast "Bogwater Lumaret", .resolve, .cast "Bear Cub"]
    (fun r => [r.life 0 == 22, onField r "Soldier" == 1]) [.once "Bogwater Lumaret", .cast "Resolute Reinforcements"],
  p "Borrowed Knowledge, their hand" { hand := ["Borrowed Knowledge", "Opt", "Stab"], theirHand := ["Opt", "Opt", "Opt"] } [.cast "Borrowed Knowledge", .pick ["mode 0"]]
    fun r => [r.handSize 0 == 3, yard r "Opt" == 1, yard r "Stab" == 1, r.handSize 1 == 3],
  p "Borrowed Knowledge, your hand" { hand := ["Borrowed Knowledge", "Opt", "Stab"], theirHand := ["Opt", "Opt", "Opt"] } [.cast "Borrowed Knowledge", .pick ["mode 1"]]
    fun r => [r.handSize 0 == 2, yard r "Opt" == 1, yard r "Stab" == 1],
  p "Cauldron of Essence" { field := ["Cauldron of Essence", "Savannah Lions"], yard := ["Serra Angel", "Opt"], theirs := ["Bear Cub"] }
    [.use "Cauldron of Essence", .pick ["Serra Angel"], .pick ["Savannah Lions"]]
    fun r => [onField r "Serra Angel" == 1, yard r "Savannah Lions" == 1, r.life 1 == 19, r.life 0 == 21, r.tapped "Cauldron of Essence"],
  p "Colorstorm Stallion" { hand := ["Colorstorm Stallion", "Opt"] } [.cast "Colorstorm Stallion", .resolve, .cast "Opt", .resolve, .attack ["Colorstorm Stallion"], .wait .endCombat]
    fun r => [r.life 1 == 16, onField r "Colorstorm Stallion" == 1],
  p "Colorstorm Stallion and a costly spell" { field := ["Colorstorm Stallion"], hand := ["Muse's Encouragement"] } [.cast "Muse's Encouragement"]
    fun r => [((r.named .battlefield "Colorstorm Stallion").filterMap fun o => (r.game.env.chars o).power) == [4, 3]],
  p "Colorstorm Stallion, ward" { field := ["Colorstorm Stallion"], theirs := ["Island"], theirHand := ["Unsummon"], noLands := true } []
    (fun r => [onField r "Colorstorm Stallion" == 1]) [.cast "Unsummon", .pick ["Colorstorm Stallion"], .yes],
  p "Colossus of the Blood Age" { hand := ["Colossus of the Blood Age", "Stroke of Midnight", "Opt", "Stab", "Forest"] }
    [.cast "Colossus of the Blood Age", .resolve, .cast "Stroke of Midnight", .pick ["Colossus of the Blood Age"], .pick ["Opt", "Forest"]]
    fun r => [r.life 1 == 17, r.life 0 == 23, yard r "Opt" == 1, inHand r "Stab" == 1, r.handSize 0 == 4],
  p "Conciliator's Duelist" { field := only ["Plains"] 2, hand := ["Conciliator's Duelist", "Stab", "Interjection"], theirs := ["Bear Cub", "Serra Angel"] }
    [.cast "Conciliator's Duelist", .resolve, .cast "Interjection", .pick ["Bear Cub"], .pick ["Serra Angel"]]
    fun r => [r.life 0 == 19, r.life 1 == 19, r.handSize 0 == 2, exiled r "Serra Angel" == 1, r.pt "Bear Cub" == some (4, 4)],
  p "Conciliator's Duelist and the next end step" { field := ["Conciliator's Duelist"], hand := ["Interjection"], theirs := ["Serra Angel"] }
    [.cast "Interjection", .pick ["Conciliator's Duelist"], .pick ["Serra Angel"], .resolve, .wait .endStep, .resolve]
    fun r => [r.count .battlefield "Serra Angel" (some 1) == 1, exiled r "Serra Angel" == 0],
  p "Cuboid Colony" { hand := ["Cuboid Colony", "Quick Study"] } (theirMain ++ [.cast "Cuboid Colony", .resolve, .cast "Quick Study"])
    fun r => [r.pt "Cuboid Colony" == some (2, 2), r.has "Cuboid Colony" .flying, r.has "Cuboid Colony" .trample],
  p "Dina's Guidance to hand" { hand := ["Dina's Guidance"], library := ["Opt", "Bear Cub"] } [.cast "Dina's Guidance", .pick ["Bear Cub"], .pick ["hand"]] fun r => [inHand r "Bear Cub" == 1],
  p "Dina's Guidance to the graveyard" { hand := ["Dina's Guidance"], library := ["Opt", "Bear Cub"] } [.cast "Dina's Guidance", .pick ["Bear Cub"], .pick ["graveyard"]]
    fun r => [yard r "Bear Cub" == 1, inLibrary r "Bear Cub" == 0],
  p "Elemental Mascot" { field := ["Elemental Mascot"], hand := ["Opt"], library := ["Forest", "Stab"] } [.cast "Opt", .pick []]
    fun r => [r.pt "Elemental Mascot" == some (2, 4), exiled r "Stab" == 0, r.has "Elemental Mascot" .flying, r.has "Elemental Mascot" .vigilance],
  p "Elemental Mascot and a costly spell" { field := ["Elemental Mascot"], hand := ["Muse's Encouragement"], library := ["Bear Cub", "Forest"] }
    ([.cast "Muse's Encouragement", .pick []] ++ nextMain ++ [.cast "Bear Cub"]) fun r => [onField r "Bear Cub" == 1, inHand r "Forest" == 1],
  p "Embrace the Paradox" { hand := ["Embrace the Paradox"], library := ["Forest", "Opt", "Stab"] } [.cast "Embrace the Paradox", .pick ["Forest"]]
    fun r => [r.handSize 0 == 2, landCount r == 16, tappedLands r == 6],
  p "Essenceknit Scholar" { hand := ["Essenceknit Scholar", "Stab"] } [.cast "Essenceknit Scholar", .resolve, .cast "Stab", .pick ["Pest"], .resolve, .wait .endStep, .resolve]
    fun r => [onField r "Pest" == 0, r.handSize 0 == 1, r.pt "Essenceknit Scholar" == some (3, 1)],
  p "Essenceknit Scholar and their creature" { hand := ["Essenceknit Scholar", "Stab"], theirs := ["Bear Cub"] }
    [.cast "Essenceknit Scholar", .resolve, .cast "Stab", .pick ["Bear Cub"], .resolve, .wait .endStep, .resolve] fun r => [onField r "Pest" == 1, yard r "Bear Cub" == 1, r.handSize 0 == 0],
  p "Fix What's Broken" { hand := ["Fix What's Broken"], yard := ["Bear Cub", "Goldvein Pick", "Savannah Lions", "Think Twice"], theirYard := ["Swab Goblin"] } [.cast "Fix What's Broken", .num 2]
    fun r => [r.life 0 == 18, onField r "Bear Cub" == 1, onField r "Goldvein Pick" == 1, yard r "Savannah Lions" == 1, yard r "Think Twice" == 1, yard r "Swab Goblin" == 1, tappedLands r == 4],
  p "Fractal Mascot" { hand := ["Fractal Mascot"], theirs := ["Bear Cub"] } [.cast "Fractal Mascot"]
    fun r => [r.pt "Fractal Mascot" == some (6, 6), r.has "Fractal Mascot" .trample, r.tapped "Bear Cub", r.counters "Bear Cub" .stun == 1],
  p "Fractal Tender" { field := ["Fractal Tender"], hand := ["Eager Glyphmage"] } [.cast "Eager Glyphmage", .resolve, .wait .endStep, .resolve]
    fun r => [r.pt "Fractal Tender" == some (4, 4), r.pt "Fractal" == some (3, 3), onField r "Fractal" == 1],
  p "Fractal Tender without a new counter" { field := ["Fractal Tender"], hand := ["Bear Cub"] } [.cast "Bear Cub", .resolve, .wait .endStep, .resolve]
    (fun r => [r.pt "Fractal Tender" == some (4, 4), onField r "Fractal" == 0]) (fix := withCounters "Fractal Tender" .p1p1 1),
  p "Fractal Tender, ward" { field := ["Fractal Tender"], theirHand := ["Unsummon"] } [] (fun r => [onField r "Fractal Tender" == 1]) [.cast "Unsummon", .pick ["Fractal Tender"], .no],
  p "Geometer's Arthropod" { field := ["Geometer's Arthropod"], hand := ["Traumatic Critique", "Opt"], library := ["Stab", "Forest", "Bear Cub", "Boltwave", "Swab Goblin"] }
    [.cast "Traumatic Critique", .num 3, .pick ["player 1"], .pick ["Forest"], .pick ["Opt"]]
    fun r => [inHand r "Forest" == 1, inHand r "Boltwave" == 1, inHand r "Swab Goblin" == 1, inLibrary r "Stab" == 1, inLibrary r "Bear Cub" == 1, r.life 1 == 17] ]

private def gold2 : List Test := [
  p "Grapple with Death" { hand := ["Grapple with Death"], theirs := ["Goldvein Pick", "Phyrexian Arena"] } [.cast "Grapple with Death", .pick ["Phyrexian Arena", "Goldvein Pick"]]
    fun r => [yard r "Goldvein Pick" == 1, r.life 0 == 21],
  p "Growth Curve" { hand := ["Growth Curve"], field := ["Bear Cub"] } [.cast "Growth Curve", .pick ["Bear Cub"]] (fun r => [r.counters "Bear Cub" .p1p1 == 6]) (fix := withCounters "Bear Cub" .p1p1 2),
  p "Hardened Academic" { hand := ["Hardened Academic", "Opt", "Dig Site Inventory"], field := ["Bear Cub"] }
    [.cast "Hardened Academic", .resolve, .use "Hardened Academic", .pick ["Dig Site Inventory"], .resolve, .cast "Dig Site Inventory", .pick ["Bear Cub"], .pick ["Hardened Academic"], .resolve,
      .attack ["Hardened Academic"], .wait .endCombat]
    fun r => [r.pt "Hardened Academic" == some (3, 2), r.pt "Bear Cub" == some (3, 3), r.life 1 == 17, r.life 0 == 23, r.has "Hardened Academic" .flying],
  p "Imperious Inkmage" { hand := ["Imperious Inkmage"], library := ["Opt", "Stab"] } [.cast "Imperious Inkmage", .pick ["Stab"]]
    fun r => [r.has "Imperious Inkmage" .vigilance, yard r "Stab" == 1, onTop r 1 == ["Opt"]],
  p "Inkling Mascot" { field := ["Inkling Mascot"], hand := ["Stab"], theirs := ["Bear Cub"], library := ["Opt"] } [.cast "Stab", .pick ["Bear Cub"], .pick ["Opt"]]
    fun r => [r.has "Inkling Mascot" .flying, yard r "Opt" == 1],
  p "Killian's Confidence" { hand := ["Killian's Confidence"], field := ["Bear Cub", "Savannah Lions"] }
    [.cast "Killian's Confidence", .pick ["Bear Cub"], .resolve, .attack ["Bear Cub", "Savannah Lions"], .wait .combatDamage, .yes, .wait .endCombat]
    fun r => [r.life 1 == 15, inHand r "Killian's Confidence" == 1, r.handSize 0 == 2, tappedLands r == 3],
  p "Killian's Confidence without paying" { yard := ["Killian's Confidence"], field := ["Bear Cub"] } [.attack ["Bear Cub"], .wait .combatDamage, .no, .wait .endCombat]
    fun r => [yard r "Killian's Confidence" == 1, tappedLands r == 0],
  p "Kirol, History Buff" { field := ["Kirol, History Buff"], yard := ["Dig Site Inventory"], library := ["Opt"] }
    [.cast "Dig Site Inventory", .pick ["Kirol, History Buff"], .resolve, .cast "Pack a Punch", .pick ["Kirol, History Buff"]]
    fun r => [r.pt "Kirol, History Buff" == some (5, 6), r.has "Kirol, History Buff" .trample, yard r "Opt" == 1, exiled r "Pack a Punch" == 0],
  p "Lluwen, Exchange Student" { hand := ["Lluwen, Exchange Student"], yard := ["Bear Cub"] }
    [.cast "Lluwen, Exchange Student", .resolve, .cast "Pest Friend", .resolve, .use "Lluwen, Exchange Student", .resolve, .cast "Pest Friend"]
    fun r => [onField r "Pest" == 2, exiled r "Bear Cub" == 1, r.pt "Lluwen, Exchange Student" == some (3, 4), exiled r "Pest Friend" == 0],
  p "Lorehold Charm, artifacts" { hand := ["Lorehold Charm"], theirs := ["Goldvein Pick", "Heraldic Banner"] } [.cast "Lorehold Charm", .pick ["mode 0"]]
    (fun r => [yard r "Heraldic Banner" == 1, onField r "Goldvein Pick" == 1]) [.pick ["Heraldic Banner"]],
  p "Lorehold Charm, return" { hand := ["Lorehold Charm"], yard := ["Serra Angel", "Bear Cub"] } [.cast "Lorehold Charm", .pick ["mode 1"], .pick ["Serra Angel", "Bear Cub"]]
    fun r => [onField r "Bear Cub" == 1, yard r "Serra Angel" == 1],
  p "Lorehold Charm, bigger creatures" { hand := ["Lorehold Charm"], field := ["Bear Cub", "Savannah Lions"] } [.cast "Lorehold Charm", .pick ["mode 2"]]
    fun r => [r.pt "Bear Cub" == some (3, 3), r.pt "Savannah Lions" == some (3, 2), r.has "Savannah Lions" .trample],
  p "Lorehold, the Historian in their upkeep" { field := ["Lorehold, the Historian"], hand := ["Forest"], library := ["Boltwave"] }
    [.wait .endStep, .wait .upkeep, .yes, .yes, .pick ["Boltwave"]] fun r => [r.life 1 == 17, tappedLands r == 2, yard r "Forest" == 1, r.game.active == 1],
  p "Lorehold, the Historian attacks at once" { hand := ["Lorehold, the Historian"] } [.cast "Lorehold, the Historian", .resolve, .attack ["Lorehold, the Historian"], .wait .endCombat]
    fun r => [r.life 1 == 15, r.has "Lorehold, the Historian" .flying],
  p "Mind into Matter" { hand := ["Mind into Matter", "Serra Angel"], library := ["Bear Cub", "Opt"] } [.cast "Mind into Matter", .num 2, .pick ["Serra Angel", "Bear Cub"]]
    fun r => [onField r "Bear Cub" == 1, r.tapped "Bear Cub", inHand r "Serra Angel" == 1, inHand r "Opt" == 1],
  p "Mind Roots" { hand := ["Mind Roots"], theirHand := ["Forest", "Opt", "Stab"] } [.cast "Mind Roots", .pick ["player 1"], .yes]
    (fun r => [r.handSize 1 == 1, landCount r == 16, tappedLands r == 4, landCount r 1 == 15, yard r "Opt" == 1]) [.pick ["Forest", "Opt"]],
  p "Mind Roots without a land" { hand := ["Mind Roots"], theirHand := ["Opt", "Stab"] } [.cast "Mind Roots", .pick ["player 1"]] fun r => [r.handSize 1 == 0, landCount r == 15],
  p "Molten Note" { hand := ["Molten Note"], field := ["Bear Cub"], theirs := ["Serra Angel"] } [.cast "Molten Note", .num 2, .pick ["Serra Angel"]]
    (fun r => [yard r "Serra Angel" == 1, !r.tapped "Bear Cub", tappedLands r == 4]) (fix := tappedAtFirst "Bear Cub"),
  p "Molten Note with flashback" { yard := ["Molten Note"], field := ["Magnigoth Sentry"] } [.cast "Molten Note", .pick ["Magnigoth Sentry"]]
    fun r => [yard r "Magnigoth Sentry" == 1, exiled r "Molten Note" == 1, tappedLands r == 8],
  p "Moment of Reckoning" { hand := ["Moment of Reckoning"], theirs := ["Bear Cub", "Phyrexian Arena"], yard := ["Serra Angel", "Opt"] }
    [.cast "Moment of Reckoning", .pick ["mode 0"], .pick ["mode 0"], .pick ["mode 1"], .pick [], .pick ["Bear Cub"], .pick ["Phyrexian Arena"], .pick ["Serra Angel"]]
    fun r => [yard r "Bear Cub" == 1, yard r "Phyrexian Arena" == 1, onField r "Serra Angel" == 1],
  p "Nita, Forum Conciliator" { field := "Nita, Forum Conciliator" :: "Bear Cub" :: only ["Plains"] 5, theirYard := ["Quick Study", "Serra Angel"], noLands := true }
    [.use "Nita, Forum Conciliator", .pick ["Quick Study"], .pick ["Bear Cub"], .resolve, .cast "Quick Study"]
    fun r => [r.handSize 0 == 2, r.pt "Nita, Forum Conciliator" == some (3, 4), yard r "Bear Cub" == 1, exiled r "Quick Study" == 1, tappedLands r == 5],
  p "Nita, Forum Conciliator and your own spells" { field := ["Nita, Forum Conciliator"], hand := ["Opt"] } [.cast "Opt"] fun r => [r.pt "Nita, Forum Conciliator" == some (2, 3)],
  p "Old-Growth Educator" { hand := ["Old-Growth Educator"] } [.cast "Old-Growth Educator"]
    fun r => [r.pt "Old-Growth Educator" == some (4, 4), r.has "Old-Growth Educator" .reach, r.has "Old-Growth Educator" .vigilance],
  p "Old-Growth Educator after gaining life" { field := ["Bear Cub"], hand := ["Oracle's Restoration", "Old-Growth Educator"] }
    [.cast "Oracle's Restoration", .pick ["Bear Cub"], .resolve, .cast "Old-Growth Educator"] fun r => [r.pt "Old-Growth Educator" == some (6, 6)],
  p "Paradox Surveyor" { hand := ["Paradox Surveyor"], library := ["Opt", "Mathemagics", "Bear Cub", "Forest", "Stab", "Boltwave"] } [.cast "Paradox Surveyor", .pick ["Bear Cub", "Mathemagics"]]
    fun r => [r.has "Paradox Surveyor" .reach, inHand r "Mathemagics" == 1, r.handSize 0 == 1, onTop r 1 == ["Boltwave"]],
  p "Pest Mascot" { field := ["Pest Mascot", "Bear Cub"], hand := ["Oracle's Restoration"] } [.cast "Oracle's Restoration", .pick ["Bear Cub"]]
    fun r => [r.pt "Pest Mascot" == some (3, 4), r.has "Pest Mascot" .trample],
  p "Practiced Scrollsmith" { hand := ["Practiced Scrollsmith"], yard := ["Bear Cub", "Forest", "Boltwave"] }
    ([.cast "Practiced Scrollsmith", .pick ["Bear Cub", "Forest", "Boltwave"]] ++ nextMain ++ [.cast "Boltwave"])
    fun r => [r.life 1 == 17, r.has "Practiced Scrollsmith" .firstStrike, yard r "Boltwave" == 1],
  { p "Practiced Scrollsmith, a turn too late" { hand := ["Practiced Scrollsmith"], yard := ["Boltwave"] }
      ([.cast "Practiced Scrollsmith"] ++ nextMain ++ nextMain ++ [.cast "Boltwave"]) fun r => [r.life 1 == 20, exiled r "Boltwave" == 1] with unfinished := true } ]

private def gold3 : List Test := [
  p "Prismari Charm, surveil" { hand := ["Prismari Charm"], library := ["Opt", "Stab", "Forest"] } [.cast "Prismari Charm", .pick ["mode 0"], .pick ["Opt", "Stab"]]
    fun r => [yard r "Opt" == 1, yard r "Stab" == 1, inHand r "Forest" == 1],
  p "Prismari Charm, damage" { hand := ["Prismari Charm"], theirs := ["Savannah Lions"] } [.cast "Prismari Charm", .pick ["mode 1"], .pick ["Savannah Lions", "player 1"]]
    fun r => [yard r "Savannah Lions" == 1, r.life 1 == 19],
  p "Prismari Charm, return" { hand := ["Prismari Charm"], theirs := ["Phyrexian Arena"] } [.cast "Prismari Charm", .pick ["mode 2"], .pick ["Forest", "Phyrexian Arena"]]
    fun r => [inHand r "Phyrexian Arena" 1 == 1],
  p "Prismari, the Inspiration" { field := ["Prismari, the Inspiration"], hand := ["Opt", "Savannah Lions", "Burst Lightning"], theirs := ["Bear Cub", "Swab Goblin"] }
    [.cast "Opt", .resolve, .cast "Savannah Lions", .resolve, .cast "Burst Lightning", .no, .pick ["player 1"], .pick ["Bear Cub"], .pick ["Swab Goblin"]]
    fun r => [r.life 1 == 18, yard r "Bear Cub" == 1, yard r "Swab Goblin" == 1, r.has "Prismari, the Inspiration" .flying],
  p "Prismari, the Inspiration, ward" { field := ["Prismari, the Inspiration"], theirHand := ["Hero's Downfall"] } []
    (fun r => [yard r "Prismari, the Inspiration" == 1, r.life 1 == 15]) [.cast "Hero's Downfall", .pick ["Prismari, the Inspiration"], .yes],
  p "Proctor's Gaze" { hand := ["Proctor's Gaze"], theirs := ["Bear Cub"], library := ["Island"] } [.cast "Proctor's Gaze", .pick ["Bear Cub"], .pick ["Island"]]
    fun r => [inHand r "Bear Cub" 1 == 1, landCount r == 16, tappedLands r == 5],
  p "Professor Dellian Fel gains life" { hand := ["Professor Dellian Fel"] } [.cast "Professor Dellian Fel", .resolve, .use "Professor Dellian Fel" 0]
    fun r => [r.life 0 == 23, r.counters "Professor Dellian Fel" .loyalty == 7],
  p "Professor Dellian Fel draws" { hand := ["Professor Dellian Fel"] } [.cast "Professor Dellian Fel", .resolve, .use "Professor Dellian Fel" 1]
    fun r => [r.life 0 == 19, r.handSize 0 == 1, r.counters "Professor Dellian Fel" .loyalty == 5],
  p "Professor Dellian Fel destroys" { hand := ["Professor Dellian Fel"], theirs := ["Serra Angel"] } [.cast "Professor Dellian Fel", .resolve, .use "Professor Dellian Fel" 2, .pick ["Serra Angel"]]
    fun r => [yard r "Serra Angel" == 1, r.counters "Professor Dellian Fel" .loyalty == 2],
  p "Professor Dellian Fel's emblem" { field := ["Professor Dellian Fel", "Bear Cub"], hand := ["Moment of Triumph"] }
    [.use "Professor Dellian Fel" 3, .resolve, .cast "Moment of Triumph", .pick ["Bear Cub"]] (fun r => [r.life 0 == 22, r.life 1 == 18, r.counters "Professor Dellian Fel" .loyalty == 1])
    (fix := withCounters "Professor Dellian Fel" .loyalty 7),
  p "Pterafractyl" { hand := ["Pterafractyl"] } [.cast "Pterafractyl", .num 3] fun r => [r.pt "Pterafractyl" == some (4, 3), r.life 0 == 22, r.has "Pterafractyl" .flying],
  p "Pterafractyl for 0" { hand := ["Pterafractyl"] } [.cast "Pterafractyl", .num 0] fun r => [yard r "Pterafractyl" == 1, r.life 0 == 22],
  p "Pursue the Past" { hand := ["Pursue the Past", "Opt"], library := ["Stab", "Forest"] } [.cast "Pursue the Past", .yes]
    fun r => [r.life 0 == 22, yard r "Opt" == 1, inHand r "Stab" == 1, inHand r "Forest" == 1],
  p "Pursue the Past with flashback, no discard" { yard := ["Pursue the Past"], hand := ["Opt"] } [.cast "Pursue the Past", .no]
    fun r => [r.life 0 == 22, r.handSize 0 == 1, inHand r "Opt" == 1, exiled r "Pursue the Past" == 1, tappedLands r == 4],
  p "Quandrix Charm counters" { hand := ["Quandrix Charm"], theirs := only ["Island"] 4, theirHand := ["Quick Study"], field := ["Forest", "Island"], noLands := true }
    [.cast "Quandrix Charm", .pick ["mode 0"], .pick ["Quick Study"]] (fun r => [yard r "Quick Study" == 1, r.handSize 1 == 0]) [.cast "Quick Study", .yes],
  p "Quandrix Charm is paid for" { hand := ["Quandrix Charm"], theirHand := ["Quick Study"] } [.cast "Quandrix Charm", .pick ["mode 0"], .pick ["Quick Study"]]
    (fun r => [r.handSize 1 == 2, tappedLands r 1 == 5]) [.cast "Quick Study", .yes],
  p "Quandrix Charm, enchantment" { hand := ["Quandrix Charm"], theirs := ["Phyrexian Arena"] } [.cast "Quandrix Charm", .pick ["mode 1"], .pick ["Phyrexian Arena"]]
    fun r => [yard r "Phyrexian Arena" == 1],
  p "Quandrix Charm, 5/5" { hand := ["Quandrix Charm"], field := ["Bear Cub"] } [.cast "Quandrix Charm", .pick ["mode 2"], .pick ["Bear Cub"]]
    (fun r => [r.pt "Bear Cub" == some (6, 6)]) (fix := withCounters "Bear Cub" .p1p1 1),
  p "Quandrix, the Proof" { hand := ["Quandrix, the Proof"], library := ["Forest", "Serra Angel", "Opt"] } [.cast "Quandrix, the Proof", .yes]
    fun r => [onField r "Serra Angel" == 1, onField r "Quandrix, the Proof" == 1, r.has "Quandrix, the Proof" .flying, r.has "Quandrix, the Proof" .trample, onTop r 1 == ["Opt"]],
  p "Quandrix, the Proof and your spells" { field := ["Quandrix, the Proof"], hand := ["Quick Study"], library := ["Serra Angel", "Boltwave", "Opt", "Stab"] } [.cast "Quick Study", .yes]
    fun r => [r.life 1 == 17, inHand r "Opt" == 1, inHand r "Stab" == 1, inLibrary r "Serra Angel" == 1],
  p "Quandrix, the Proof and flashback" { field := ["Quandrix, the Proof"], yard := ["Think Twice"], library := ["Boltwave", "Opt"] } [.cast "Think Twice"]
    fun r => [inHand r "Boltwave" == 1, r.life 1 == 20],
  p "Rapturous Moment" { hand := ["Rapturous Moment", "Opt", "Stab", "Fire Elemental"], field := only ["Island"] 5 ++ ["Mountain"], noLands := true }
    [.cast "Rapturous Moment", .pick ["Opt", "Stab"], .resolve, .cast "Fire Elemental"] fun r => [onField r "Fire Elemental" == 1, r.handSize 0 == 3, yard r "Opt" == 1, yard r "Stab" == 1],
  p "Render Speechless" { hand := ["Render Speechless"], field := ["Bear Cub"], theirHand := ["Forest", "Opt", "Stab"] } [.cast "Render Speechless", .pick ["Bear Cub"], .pick ["Forest", "Stab"]]
    fun r => [yard r "Stab" == 1, r.handSize 1 == 2, r.pt "Bear Cub" == some (4, 4)],
  p "Resonating Lute" { field := ["Resonating Lute", "Forest", "Forest"], hand := ["Rapturous Moment", "Slagstorm"], noLands := true } [.cast "Slagstorm", .pick ["mode 1"]]
    (fun r => [r.life 1 == 17, tappedLands r == 2]) (fix := withoutAbility "Forest" 0),
  p "Resonating Lute draws" { field := ["Resonating Lute"], hand := only ["Opt"] 7 } [.use "Resonating Lute"] fun r => [r.handSize 0 == 8],
  p "Resonating Lute with a small hand" { field := ["Resonating Lute"], hand := only ["Opt"] 6 } [.use "Resonating Lute"] (fun r => [r.game.turn == 7, r.handSize 0 == 8]),
  p "Root Manipulation" { hand := ["Root Manipulation"], field := ["Bear Cub", "Savannah Lions"] } [.cast "Root Manipulation", .resolve, .attack ["Bear Cub", "Savannah Lions"], .wait .endCombat]
    fun r => [r.life 0 == 22, r.life 1 == 12, r.has "Bear Cub" .menace],
  p "Sanar, Unfinished Genius" { hand := ["Sanar, Unfinished Genius"], library := ["Forest", "Bear Cub", "Boltwave"] } [.cast "Sanar, Unfinished Genius", .resolve, .cast "Wild Idea", .pick ["Bear Cub", "Boltwave"]]
    fun r => [r.pt "Sanar, Unfinished Genius" == some (0, 4), inHand r "Boltwave" == 1, exiled r "Wild Idea" == 0],
  p "Sanar, Unfinished Genius makes a Treasure" { field := ["Sanar, Unfinished Genius"], hand := ["Opt"] } [.cast "Opt", .resolve, .use "Sanar, Unfinished Genius"]
    fun r => [onField r "Treasure" == 1, r.tapped "Sanar, Unfinished Genius"],
  { p "Sanar, Unfinished Genius without a spell" { field := ["Sanar, Unfinished Genius"], hand := ["Bear Cub"] } [.cast "Bear Cub", .resolve, .use "Sanar, Unfinished Genius"]
      fun r => [onField r "Treasure" == 0] with unfinished := true },
  p "Scolding Administrator" { field := ["Scolding Administrator", "Bear Cub"], hand := ["Interjection", "Hero's Downfall"] }
    [.cast "Interjection", .pick ["Scolding Administrator"], .resolve, .cast "Hero's Downfall", .pick ["Scolding Administrator"], .pick ["Bear Cub"], .resolve]
    fun r => [yard r "Scolding Administrator" == 1, r.counters "Bear Cub" .p1p1 == 2],
  p "Scolding Administrator without counters" { field := ["Scolding Administrator", "Bear Cub"], theirHand := ["Hero's Downfall"] } []
    (fun r => [yard r "Scolding Administrator" == 1, r.pt "Bear Cub" == some (2, 2)]) [.cast "Hero's Downfall", .pick ["Scolding Administrator"]] ]

private def gold4 : List Test := [
  p "Silverquill Charm, counters" { hand := ["Silverquill Charm"], field := ["Bear Cub"] } [.cast "Silverquill Charm", .pick ["mode 0"], .pick ["Bear Cub"]] fun r => [r.pt "Bear Cub" == some (4, 4)],
  p "Silverquill Charm, exile" { hand := ["Silverquill Charm"], theirs := ["Serra Angel", "Bear Cub"] } [.cast "Silverquill Charm", .pick ["mode 1"], .pick ["Serra Angel", "Bear Cub"]]
    fun r => [exiled r "Bear Cub" == 1, onField r "Serra Angel" == 1],
  p "Silverquill Charm, life" { hand := ["Silverquill Charm"] } [.cast "Silverquill Charm", .pick ["mode 2"]] fun r => [r.life 0 == 23, r.life 1 == 17],
  p "Silverquill, the Disputant" { field := ["Silverquill, the Disputant", "Bear Cub"], hand := ["Burst Lightning"], theirs := ["Swab Goblin"] }
    [.cast "Burst Lightning", .no, .yes, .pick ["player 1"], .pick ["Bear Cub"], .pick ["Swab Goblin"]]
    fun r => [yard r "Bear Cub" == 1, r.life 1 == 18, yard r "Swab Goblin" == 1, r.has "Silverquill, the Disputant" .flying, r.has "Silverquill, the Disputant" .vigilance],
  p "Silverquill, the Disputant without a sacrifice" { field := ["Silverquill, the Disputant"], hand := ["Boltwave"] } [.cast "Boltwave", .no] fun r => [r.life 1 == 17, onField r "Silverquill, the Disputant" == 1],
  p "Snooping Page" { field := ["Snooping Page"], hand := ["Stab"], theirs := ["Bear Cub", "Savannah Lions"] }
    [.cast "Stab", .pick ["Savannah Lions"], .resolve, .attack ["Snooping Page"], .wait .endCombat]
    (fun r => [r.life 1 == 18, r.life 0 == 19, r.handSize 0 == 1, !canBlock r "Bear Cub" "Snooping Page"]),
  p "Social Snub" { hand := ["Social Snub"], field := ["Bear Cub", "Savannah Lions", "Serra Angel"], theirs := ["Swab Goblin", "Savannah Lions", "Serra Angel"] }
    [.cast "Social Snub", .yes, .pick ["Bear Cub"], .pick ["Savannah Lions"]]
    (fun r => [r.count .battlefield "Serra Angel" (some 0) == 1, r.count .battlefield "Serra Angel" (some 1) == 1, onField r "Bear Cub" + onField r "Swab Goblin" + onField r "Savannah Lions" == 0,
      r.life 0 == 22, r.life 1 == 18]) [.pick ["Swab Goblin"], .pick ["Savannah Lions"]],
  p "Social Snub without a creature" { hand := ["Social Snub"], theirs := ["Swab Goblin", "Savannah Lions"] } [.cast "Social Snub"]
    (fun r => [yard r "Savannah Lions" == 1, onField r "Swab Goblin" == 1, r.life 0 == 21]) [.pick ["Savannah Lions"]],
  p "Spectacular Skywhale" { field := ["Spectacular Skywhale"], hand := ["Opt"] } [.cast "Opt"] fun r => [r.pt "Spectacular Skywhale" == some (4, 4), r.has "Spectacular Skywhale" .flying],
  p "Spectacular Skywhale and a costly spell" { field := ["Spectacular Skywhale"], hand := ["Muse's Encouragement"] } [.cast "Muse's Encouragement"]
    fun r => [r.counters "Spectacular Skywhale" .p1p1 == 3, r.pt "Spectacular Skywhale" == some (4, 7)],
  p "Spirit Mascot" { field := ["Spirit Mascot"], yard := ["Dig Site Inventory"] } [.cast "Dig Site Inventory", .pick ["Spirit Mascot"]]
    fun r => [r.counters "Spirit Mascot" .p1p1 == 2],
  p "Splatter Technique, cards" { hand := ["Splatter Technique"] } [.cast "Splatter Technique", .pick ["mode 0"]] fun r => [r.handSize 0 == 4],
  p "Splatter Technique, damage" { hand := ["Splatter Technique"], field := ["Fractal Mascot"], theirs := ["Serra Angel", "Ajani, Caller of the Pride"] } [.cast "Splatter Technique", .pick ["mode 1"]]
    (fun r => [yard r "Serra Angel" == 1, damageOn r "Fractal Mascot" == [4], r.counters "Ajani, Caller of the Pride" .loyalty == 2, r.life 1 == 20])
    (fix := withCounters "Ajani, Caller of the Pride" .loyalty 6),
  p "Stadium Tidalmage" { hand := ["Stadium Tidalmage", "Opt"], library := ["Stab"] } [.cast "Stadium Tidalmage", .yes, .pick ["Opt"]] fun r => [yard r "Opt" == 1, inHand r "Stab" == 1],
  p "Stadium Tidalmage attacks" { field := ["Stadium Tidalmage"], hand := ["Opt"], library := ["Stab"] } [.attack ["Stadium Tidalmage"], .yes, .pick ["Stab"], .wait .endCombat]
    fun r => [yard r "Stab" == 1, inHand r "Opt" == 1, r.life 1 == 16],
  p "Startled Relic Sloth" { field := ["Startled Relic Sloth"], theirYard := ["Opt", "Stab"] } [.wait .beginCombat, .pick ["Stab"], .resolve, .attack ["Startled Relic Sloth"], .wait .endCombat]
    fun r => [exiled r "Stab" == 1, yard r "Opt" == 1, r.life 0 == 24, r.life 1 == 16, r.has "Startled Relic Sloth" .trample],
  p "Stirring Honormancer" { hand := ["Stirring Honormancer"], field := ["Bear Cub", "Savannah Lions"], library := ["Opt", "Stab", "Forest", "Boltwave"] } [.cast "Stirring Honormancer", .pick ["Stab"]]
    fun r => [inHand r "Stab" == 1, yard r "Opt" == 1, yard r "Forest" == 1, onTop r 1 == ["Boltwave"], r.pt "Stirring Honormancer" == some (4, 5)],
  p "Stress Dream" { hand := ["Stress Dream"], theirs := ["Serra Angel"], library := ["Opt", "Stab", "Forest"] } [.cast "Stress Dream", .pick ["Serra Angel"], .pick ["Stab"]]
    fun r => [yard r "Serra Angel" == 1, inHand r "Stab" == 1, r.handSize 0 == 1, onTop r 1 == ["Forest"], (onTop r 30).getLast? == some "Opt"],
  p "Suspend Aggression" { hand := ["Suspend Aggression"], theirs := ["Bear Cub"], library := ["Opt"] }
    ([.cast "Suspend Aggression", .pick ["Bear Cub"]] ++ nextMain ++ [.cast "Opt"])
    (fun r => [r.count .battlefield "Bear Cub" (some 1) == 1, yard r "Opt" == 1]) [.wait .main1 true, .cast "Bear Cub"],
  p "Tam, Observant Sequencer" { field := ["Tam, Observant Sequencer"], hand := ["Forest"] } [.play "Forest", .resolve, .cast "Deep Sight"]
    fun r => [r.pt "Tam, Observant Sequencer" == some (4, 3), r.life 0 == 21, r.handSize 0 == 1, exiled r "Deep Sight" == 0],
  p "Teacher's Pest" { field := ["Teacher's Pest"], theirs := ["Bear Cub"] } [.attack ["Teacher's Pest"], .wait .endCombat]
    (fun r => [r.life 0 == 21, r.life 1 == 19, r.has "Teacher's Pest" .menace]) [.block [("Bear Cub", "Teacher's Pest")]],
  p "Teacher's Pest comes back" { yard := ["Teacher's Pest"] } [.use "Teacher's Pest"] fun r => [onField r "Teacher's Pest" == 1, r.tapped "Teacher's Pest", tappedLands r == 2],
  p "Traumatic Critique" { hand := ["Traumatic Critique", "Opt"], theirs := ["Serra Angel"] } [.cast "Traumatic Critique", .num 4, .pick ["Serra Angel"], .pick ["Opt"]]
    fun r => [yard r "Serra Angel" == 1, r.handSize 0 == 2, yard r "Opt" == 1],
  p "Vibrant Outburst" { hand := ["Vibrant Outburst"], theirs := ["Serra Angel"] } [.cast "Vibrant Outburst", .pick ["player 1"], .pick ["Serra Angel"]]
    fun r => [r.life 1 == 17, r.tapped "Serra Angel"],
  p "Vicious Rivalry" { hand := ["Vicious Rivalry"], field := ["Serra Angel"], theirs := ["Bear Cub", "Savannah Lions", "Goldvein Pick", "Phyrexian Arena", "Magnigoth Sentry"] } [.cast "Vicious Rivalry", .num 2]
    fun r => [r.life 0 == 18, yard r "Bear Cub" == 1, yard r "Savannah Lions" == 1, yard r "Goldvein Pick" == 1, onField r "Phyrexian Arena" == 1, onField r "Serra Angel" == 1, onField r "Magnigoth Sentry" == 1],
  p "Visionary's Dance" { hand := ["Visionary's Dance"] } [.cast "Visionary's Dance"] fun r => [onField r "Elemental" == 2, r.pt "Elemental" == some (3, 3), r.has "Elemental" .flying],
  p "Visionary's Dance from hand" { hand := ["Visionary's Dance"], library := ["Opt", "Stab", "Forest"] } [.use "Visionary's Dance", .pick ["Stab"]]
    fun r => [inHand r "Stab" == 1, yard r "Opt" == 1, yard r "Visionary's Dance" == 1, tappedLands r == 2, onTop r 1 == ["Forest"]],
  p "Wilt in the Heat" { hand := ["Wilt in the Heat"], theirs := ["Serra Angel"] } [.cast "Wilt in the Heat", .pick ["Serra Angel"]] fun r => [exiled r "Serra Angel" == 1, tappedLands r == 4],
  p "Wilt in the Heat for less" { hand := ["Wilt in the Heat"], yard := ["Dig Site Inventory"], field := ["Bear Cub"], theirs := ["Fractal Mascot"] }
    [.cast "Dig Site Inventory", .pick ["Bear Cub"], .resolve, .cast "Wilt in the Heat", .pick ["Fractal Mascot"]] fun r => [damageOn r "Fractal Mascot" == [5], tappedLands r == 3],
  p "Witherbloom Charm, sacrifice" { hand := ["Witherbloom Charm"], field := ["Bear Cub"] } [.cast "Witherbloom Charm", .pick ["mode 0"], .yes, .pick ["Bear Cub"]]
    fun r => [yard r "Bear Cub" == 1, r.handSize 0 == 2],
  p "Witherbloom Charm, life" { hand := ["Witherbloom Charm"] } [.cast "Witherbloom Charm", .pick ["mode 1"]] fun r => [r.life 0 == 25],
  p "Witherbloom Charm, destroy" { hand := ["Witherbloom Charm"], theirs := ["Phyrexian Arena", "Goldvein Pick"] } [.cast "Witherbloom Charm", .pick ["mode 2"], .pick ["Phyrexian Arena", "Goldvein Pick"]]
    fun r => [yard r "Goldvein Pick" == 1],
  p "Witherbloom, the Balancer" { hand := ["Witherbloom, the Balancer", "Quick Study"], field := ["Bear Cub", "Savannah Lions", "Swab Goblin"], theirs := ["Serra Angel"] }
    [.cast "Witherbloom, the Balancer", .resolve, .cast "Quick Study"]
    fun r => [tappedLands r == 6, r.handSize 0 == 2, r.has "Witherbloom, the Balancer" .flying, r.has "Witherbloom, the Balancer" .deathtouch],
  p "Zaffai and the Tempests" { field := ["Zaffai and the Tempests"], hand := ["Muse's Encouragement"], noLands := true } [.cast "Muse's Encouragement" 1]
    fun r => [r.pt "Zaffai and the Tempests" == some (5, 7), onField r "Elemental" == 1],
  { p "Zaffai and the Tempests only once a turn" { field := ["Zaffai and the Tempests"], hand := ["Boltwave", "Boltwave"], noLands := true } [.cast "Boltwave" 1, .resolve, .cast "Boltwave" 1, .wait .endStep, .cast "Boltwave" 1]
      fun r => [r.life 1 == 14] with unfinished := true } ]

def gold : List Test := gold1 ++ gold2 ++ gold3 ++ gold4

end MTG.Test.SOS
