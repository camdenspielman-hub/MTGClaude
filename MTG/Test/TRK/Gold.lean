import MTG.Test.TRK.Helpers

/-! # Scenarios for Star Trek: multicolored cards -/

namespace MTG.Test.TRK
open MTG.Cards

private def first : List Test := [
  p "All Good Things..." { hand := ["All Good Things...", "Bear Cub"], library := ["Opt", "Stab"] } [.cast "All Good Things...", .pick ["Bear Cub"]]
    fun r => [exiled r "Bear Cub" == 1, inHand r "Opt" == 1, inHand r "Stab" == 1],
  p "All Good Things... with one card type" { hand := ["All Good Things...", "Bear Cub", "Savannah Lions", "Serra Angel"] }
    ([.cast "All Good Things...", .pick ["Bear Cub"]] ++ nextMain ++ [.pick ["Savannah Lions"]] ++ nextMain ++ [.pick ["Serra Angel"]] ++ nextMain)
    fun r => [r.life 0 == 30, exiled r "Serra Angel" == 1, yard r "All Good Things..." == 1],
  p "All Good Things... with different types" { hand := ["All Good Things...", "Bear Cub", "Opt", "Serra Angel"] }
    ([.cast "All Good Things...", .pick ["Bear Cub"]] ++ nextMain ++ [.pick ["Opt"]] ++ nextMain ++ [.pick ["Serra Angel"]] ++ nextMain)
    fun r => [r.life 0 == 20, exiled r "Serra Angel" == 1, yard r "All Good Things..." == 1],
  p "Borg Cube" { field := ["Vexing Drone", "Darksteel Colossus", "Bear Cub"], hand := ["Borg Cube"], theirs := ["Serra Angel"] } [.cast "Borg Cube", .pick ["Serra Angel"]]
    fun r => [exiled r "Serra Angel" == 1, tappedLands r == 5],
  p "Borg Cube attacks" { field := ["Darksteel Colossus", "Gigantosaurus"], hand := ["Borg Cube"], theirs := ["Bear Cub", "Serra Angel"] }
    ([.cast "Borg Cube", .pick ["Bear Cub"], .resolve, .use "Borg Cube", .pick ["Gigantosaurus"], .resolve, .use "Borg Cube", .pick ["Darksteel Colossus"]] ++ nextMain ++
      [.attack ["Borg Cube"], .pick [], .pick ["Bear Cub"], .wait .main2])
    fun r => [r.life 1 == 14, controls r 0 "Bear Cub" == 1, hasType r "Bear Cub" .borg, onField r "Serra Angel" == 1, r.has "Darksteel Colossus" .flying, !r.has "Gigantosaurus" .flying],
  p "Borg Cube exiles again" { field := ["Borg Cube"], theirs := ["Bear Cub"] } [.attack ["Borg Cube"], .pick ["Bear Cub"], .wait .main2]
    (fun r => [exiled r "Bear Cub" == 1, r.life 1 == 14]) (fix := charged "Borg Cube" 12),
  p "The City on the Edge of Forever" { field := ["Bear Cub"], hand := ["The City on the Edge of Forever"], theirs := ["Serra Angel", "Goldvein Pick", "Phyrexian Arena"] }
    [.cast "The City on the Edge of Forever"]
    fun r => [onField r "Bear Cub" == 0, onField r "Serra Angel" == 0, onField r "Goldvein Pick" == 0, onField r "Phyrexian Arena" == 1, r.pt "Human" == some (0, 1)],
  p "The City on the Edge of Forever goes on" { field := ["Bear Cub"], hand := ["The City on the Edge of Forever"], theirs := ["Serra Angel"] }
    ([.cast "The City on the Edge of Forever"] ++ nextMain)
    fun r => [onField r "Bear Cub" == 0, onField r "Serra Angel" == 0, onField r "Human" == 1, r.life 0 == 18, r.life 1 == 18, r.handSize 0 == 3],
  p "The City on the Edge of Forever ends" { field := ["Bear Cub"], hand := ["The City on the Edge of Forever"], theirs := ["Serra Angel"] }
    ([.cast "The City on the Edge of Forever"] ++ nextMain ++ nextMain ++ nextMain)
    fun r => [onField r "Bear Cub" == 1, onField r "Serra Angel" == 1, onField r "Human" == 0, r.life 0 == 23],
  p "Cleveland Booker, Empath" { field := ["Cleveland Booker, Empath"], hand := ["Forest"], theirs := ["Bear Cub"] } [.play "Forest", .resolve, .use "Cleveland Booker, Empath"]
    fun r => [r.pt "Worm" == some (4, 2), r.pt "Cleveland Booker, Empath" == some (4, 2), !canBlock r "Worm" "Bear Cub", canBlock r "Cleveland Booker, Empath" "Bear Cub"],
  p "Constable Odo, stun" { hand := ["Constable Odo"], theirs := ["Bear Cub"] } [.cast "Constable Odo", .pick ["mode 0"], .pick ["Bear Cub"]]
    fun r => [r.tapped "Bear Cub", r.counters "Bear Cub" .stun == 2],
  p "Constable Odo, Clues" { hand := ["Constable Odo"] } [.cast "Constable Odo", .pick ["mode 1"]] fun r => [onField r "Clue" == 2],
  p "Dal R'El, Augment Orphan" { field := ["Dal R'El, Augment Orphan"], hand := ["Bajor", "Moopsy"], noLands := true } [.play "Bajor", .pick ["MTG.ManaType.color (MTG.Color.green)"], .resolve, .cast "Moopsy"]
    fun r => [onField r "Moopsy" == 1],
  p "Dal R'El sacrifices a land" { field := ["Dal R'El, Augment Orphan"] } [.use "Dal R'El, Augment Orphan", .pick ["Plains"]] fun r => [yard r "Plains" == 1, r.handSize 0 == 1],
  p "Daniels, Temporal Agent" { hand := ["Daniels, Temporal Agent"], yard := ["Bear Cub", "Opt"] } [.cast "Daniels, Temporal Agent", .pick ["Bear Cub"]] fun r => [inHand r "Bear Cub" == 1],
  p "Daniels from the graveyard" { yard := ["Daniels, Temporal Agent"], library := ["Opt"] } [.use "Daniels, Temporal Agent"]
    fun r => [r.life 0 == 22, inLibrary r "Daniels, Temporal Agent" == 1, onTop r 1 == ["Opt"]],
  p "Dathon, His Heart Open" { field := ["Dathon, His Heart Open"], hand := ["Phyrexian Arena"] } [.cast "Phyrexian Arena"] fun r => [r.handSize 0 == 1, r.life 1 == 20],
  p "Dathon tells a story" { field := ["Dathon, His Heart Open"], hand := ["The Naked Time"], library := ["Opt"] } [.cast "The Naked Time"] fun r => [r.life 1 == 18, inHand r "Opt" == 1],
  p "Dathon and a counter" { field := ["Dathon, His Heart Open", "Support Mission"] } [.use "Dathon, His Heart Open", .pick ["Support Mission"]]
    (fun r => [r.counters "Support Mission" quest == 3, tappedLands r == 2]) (fix := withCounters "Support Mission" quest 2),
  p "The Doctor, EMH" { field := ["Bear Cub", "Savannah Lions", "Fire Elemental"], hand := ["The Doctor, EMH"] } [.cast "The Doctor, EMH", .pick ["Bear Cub"]]
    (fun r => [r.counters "Bear Cub" .p1p1 == 2, r.counters "Savannah Lions" .p1p1 == 2, r.counters "Fire Elemental" .p1p1 == 0, r.counters "The Doctor, EMH" .p1p1 == 0])
    (fix := withCounters "Savannah Lions" .p1p1 1),
  p "The Doctor, EMH heals somebody else" { field := ["Bear Cub"], hand := ["The Doctor, EMH"], theirs := ["Serra Angel"] } [.cast "The Doctor, EMH", .pick ["Serra Angel"]]
    fun r => [r.counters "Serra Angel" .p1p1 == 1, r.counters "Bear Cub" .p1p1 == 0],
  p "The Duras Sisters" { field := ["The Duras Sisters"], hand := ["Stab"] } [.cast "Stab", .pick ["The Duras Sisters"]] fun r => [r.pt "Klingon Warrior" == some (2, 1), r.has "Klingon Warrior" .haste],
  p "D'Vana Tendi untaps" { field := ["D'Vana Tendi, Optimistic Ensign", "Bear Cub"] } [.use "D'Vana Tendi, Optimistic Ensign", .pick ["Bear Cub"]]
    (fun r => [!r.tapped "Bear Cub", r.tapped "D'Vana Tendi, Optimistic Ensign"]) (fix := tappedAtFirst "Bear Cub"),
  p "D'Vana Tendi surveils" { field := ["D'Vana Tendi, Optimistic Ensign"], library := ["Opt"] } [.use "D'Vana Tendi, Optimistic Ensign" 1, .pick ["Opt"]] fun r => [yard r "Opt" == 1, tappedLands r == 3] ]

private def second : List Test := [
  p "Gowron, Eager for Battle" { field := ["Gowron, Eager for Battle", "The Duras Sisters", "Bear Cub"] } [.use "Gowron, Eager for Battle", .pick ["The Duras Sisters"]]
    fun r => [r.has "Gowron, Eager for Battle" .trample, r.pt "Gowron, Eager for Battle" == some (4, 4), r.handSize 0 == 1, r.life 0 == 19, onField r "Klingon Warrior" == 1],
  p "Gowron and a bear" { field := ["Gowron, Eager for Battle", "The Duras Sisters", "Bear Cub"] } [.use "Gowron, Eager for Battle", .pick ["Bear Cub"]]
    fun r => [r.has "Gowron, Eager for Battle" .trample, r.pt "Gowron, Eager for Battle" == some (4, 4), r.handSize 0 == 0, r.life 0 == 20],
  p "Gray and Adira, Forever Joined" { field := ["Gray and Adira, Forever Joined", "Serra Angel"], hand := ["Opt"] }
    [.cast "Opt", .resolve, .wait .beginCombat, .pick ["Serra Angel"], .attack ["Serra Angel", "Serra Angel"], .wait .main2] fun r => [r.life 1 == 12],
  p "Gray and Adira twice" { field := ["Gray and Adira, Forever Joined"], hand := ["Opt"] } [.cast "Opt", .resolve, .pick ["Gray and Adira, Forever Joined"], .wait .declareAttackers]
    fun r => [onField r "Gray and Adira, Forever Joined" == 2],
  p "Gray and Adira's copy goes away" { field := ["Gray and Adira, Forever Joined", "Serra Angel"], hand := ["Opt"] } [.cast "Opt", .resolve, .pick ["Serra Angel"], .wait .endStep]
    fun r => [onField r "Serra Angel" == 1],
  p "Gray and Adira after a creature spell" { field := ["Gray and Adira, Forever Joined"], hand := ["Bear Cub"] } [.cast "Bear Cub", .resolve, .wait .declareAttackers]
    fun r => [onField r "Bear Cub" == 1, onField r "Gray and Adira, Forever Joined" == 1],
  p "Hemmer, Fixing What Is Broken" { field := ["Hemmer, Fixing What Is Broken", "Deep Space 9", "Goldvein Pick"], hand := ["Opt"] }
    [.attack ["Hemmer, Fixing What Is Broken"], .pick ["Opt"], .wait .main2] fun r => [r.life 1 == 18, yard r "Opt" == 1, r.handSize 0 == 1, r.has "Deep Space 9" .hexproof, !r.has "Goldvein Pick" .hexproof],
  p "Hemmer on the other player's turn" { field := ["Hemmer, Fixing What Is Broken", "Deep Space 9"] } [.wait .endStep, .wait .upkeep] fun r => [!r.has "Deep Space 9" .hexproof],
  p "Hit It!" { hand := ["Hit It!", "Bear Cub"], library := ["Opt", "Bajor", "Serra Angel", "Stab", "Forest", "Boltwave"] }
    [.cast "Hit It!", .pick ["Bajor"], .resolve, .cast "Bear Cub", .resolve, .attack ["Bear Cub"], .wait .main2]
    fun r => [r.life 1 == 18, onField r "Bajor" == 1, r.tapped "Bajor", yard r "Forest" == 1, yard r "Serra Angel" == 1, yard r "Opt" == 1, onTop r 1 == ["Boltwave"]],
  p "The Inner Light" { hand := ["The Inner Light"], yard := ["Serra Angel", "Fire Elemental"] }
    ([.cast "The Inner Light", .pick ["Serra Angel"]] ++ nextMain ++ [.pick ["Serra Angel"], .resolve, .attack ["Serra Angel"]] ++ nextMain)
    fun r => [r.life 1 == 16, r.life 0 == 24, r.handSize 0 == 6, onField r "Treasure" == 1],
  cant <| p "The Inner Light and a red creature" { hand := ["The Inner Light"], yard := ["Serra Angel", "Fire Elemental"] } [.cast "The Inner Light", .pick ["Fire Elemental"]]
    fun r => [yard r "Fire Elemental" == 1],
  p "Kira Nerys, Firebrand" { field := ["Kira Nerys, Firebrand"], hand := ["Resolute Reinforcements"] } [.attack ["Kira Nerys, Firebrand"], .wait .declareAttackers, .cast "Resolute Reinforcements", .wait .main2]
    fun r => [r.life 1 == 12, r.tapped "Soldier", r.tapped "Resolute Reinforcements"],
  p "Kira Nerys at rest" { field := ["Kira Nerys, Firebrand"], hand := ["Savannah Lions"] } [.cast "Savannah Lions"]
    fun r => [r.pt "Savannah Lions" == some (3, 2), !r.tapped "Savannah Lions", r.has "Kira Nerys, Firebrand" .trample],
  p "Kirk, Commanding Officer" { field := ["Kirk, Commanding Officer", "Fire Elemental"], library := ["Opt"] } [.attack ["Kirk, Commanding Officer"], .wait .main2, .cast "Opt"]
    fun r => [r.life 1 == 17, yard r "Opt" == 1],
  p "Kirk without enough power" { field := ["Kirk, Commanding Officer", "Serra Angel"], library := ["Opt"] } [.attack ["Kirk, Commanding Officer"], .wait .main2]
    fun r => [r.life 1 == 17, onTop r 1 == ["Opt"]],
  p "Kirk destroys something" { field := ["Kirk, Commanding Officer"], theirs := ["Goldvein Pick", "Phyrexian Arena"] } [.use "Kirk, Commanding Officer", .pick ["Phyrexian Arena"]]
    fun r => [yard r "Phyrexian Arena" == 1, yard r "Kirk, Commanding Officer" == 1],
  p "Live Long and Prosper" { hand := ["Live Long and Prosper", "Opt", "Stab"], theirHand := ["Cancel"] } [.cast "Live Long and Prosper"]
    (fun r => [r.life 0 == 40, r.handSize 0 == 4, yard r "Cancel" == 1]) [.cast "Cancel", .pick ["Live Long and Prosper"]],
  p "Live Long and Prosper, a large hand" { hand := ["Live Long and Prosper", "Opt", "Opt", "Opt", "Opt", "Opt"] } [.cast "Live Long and Prosper", .wait .endStep, .wait .upkeep]
    fun r => [r.handSize 0 == 10],
  p "Live Long and Prosper, the next turn" { hand := ["Live Long and Prosper", "Opt", "Opt", "Opt", "Opt", "Opt"] } ([.cast "Live Long and Prosper"] ++ nextMain ++ [.wait .endStep, .wait .upkeep])
    fun r => [r.handSize 0 == 7],
  p "Locutus, the One Who Speaks" { field := ["Locutus, the One Who Speaks", "Vexing Drone", "Bear Cub", "Goldvein Pick"], theirs := ["Diamond Mare"] } []
    fun r => [r.pt "Locutus, the One Who Speaks" == some (2, 2), r.pt "Vexing Drone" == some (3, 3), r.pt "Bear Cub" == some (2, 2), r.pt "Diamond Mare" == some (1, 3)],
  p "Locutus from hand" { hand := ["Locutus, the One Who Speaks"], theirs := ["Bear Cub"] } [.use "Locutus, the One Who Speaks", .pick ["Bear Cub"]]
    fun r => [yard r "Bear Cub" == 1, r.life 0 == 22, yard r "Locutus, the One Who Speaks" == 1],
  p "Lore, Positronic Provocateur, power" { field := ["Bear Cub"], hand := ["Lore, Positronic Provocateur"], theirs := ["Serra Angel"] } [.cast "Lore, Positronic Provocateur", .pick ["mode 0"], .pick ["Bear Cub"]]
    fun r => [r.pt "Bear Cub" == some (3, 2), !canBlock r "Serra Angel" "Bear Cub"],
  p "Lore, Positronic Provocateur, surveil" { hand := ["Lore, Positronic Provocateur"], library := ["Opt", "Stab"] } [.cast "Lore, Positronic Provocateur", .pick ["mode 1"], .pick ["Stab"]]
    fun r => [yard r "Stab" == 1, onTop r 1 == ["Opt"]],
  p "L'Rell, Fierce Visionary" { field := ["L'Rell, Fierce Visionary"] } [.wait .beginCombat, .attack ["Klingon Warrior"], .wait .endStep] fun r => [r.life 1 == 18, onField r "Klingon Warrior" == 0],
  p "L'Rell sacrifices" { field := ["L'Rell, Fierce Visionary", "Goldvein Pick", "Bear Cub"], library := ["Opt"] } [.use "L'Rell, Fierce Visionary", .pick ["Goldvein Pick"], .pick ["Opt"]]
    fun r => [yard r "Goldvein Pick" == 1, yard r "Opt" == 1] ]

private def third : List Test := [
  p "Mirror Universe Intrusion" { hand := ["Mirror Universe Intrusion"], theirs := ["Bear Cub", "Serra Angel"] } [.cast "Mirror Universe Intrusion", .no, .pick ["Bear Cub"]]
    fun r => [controls r 0 "Bear Cub" == 1, controls r 0 "Serra Angel" == 0, tappedLands r == 3, (r.named .battlefield "Bear Cub" (some 0)).all fun o => (r.game.env.chars o).hasKeyword .menace],
  p "Mirror Universe Intrusion with kicker" { hand := ["Mirror Universe Intrusion"], theirs := ["Bear Cub", "Serra Angel"] } [.cast "Mirror Universe Intrusion", .yes]
    fun r => [controls r 0 "Bear Cub" == 1, controls r 0 "Serra Angel" == 1, controls r 1 "Bear Cub" == 1, tappedLands r == 9],
  p "Nog, Ambitious Cadet" { field := ["Nog, Ambitious Cadet"], library := ["Opt", "Stab"] } [.use "Nog, Ambitious Cadet", .resolve, .attack ["Nog, Ambitious Cadet"], .pick ["Opt", "Stab"], .wait .main2]
    fun r => [r.life 1 == 17, yard r "Opt" == 1, yard r "Stab" == 1, r.pt "Nog, Ambitious Cadet" == some (3, 4), hasType r "Nog, Ambitious Cadet" .scout,
      hasType r "Nog, Ambitious Cadet" .ferengi, !hasType r "Nog, Ambitious Cadet" .rogue, r.has "Nog, Ambitious Cadet" .menace],
  p "Nog becomes an officer" { field := ["Nog, Ambitious Cadet"], hand := ["Forest"], yard := ["Bajor", "Bear Cub"] }
    [.use "Nog, Ambitious Cadet", .resolve, .use "Nog, Ambitious Cadet" 1, .resolve, .play "Forest", .play "Bajor"]
    fun r => [landCount r == 17, onField r "Bajor" == 1, hasType r "Nog, Ambitious Cadet" .officer, !hasType r "Nog, Ambitious Cadet" .scout, r.pt "Nog, Ambitious Cadet" == some (3, 4)],
  cant <| p "Nog skips a rank" { field := ["Nog, Ambitious Cadet"], yard := ["Bajor"] } [.use "Nog, Ambitious Cadet" 1, .resolve, .play "Bajor"]
    fun r => [yard r "Bajor" == 1, hasType r "Nog, Ambitious Cadet" .rogue, r.pt "Nog, Ambitious Cadet" == some (2, 2)],
  p "Phlox, Unorthodox Doctor" { field := ["Phlox, Unorthodox Doctor", "Bear Cub", "Savannah Lions"] } [.attack ["Bear Cub", "Savannah Lions"], .wait .main2]
    (fun r => [r.handSize 0 == 1, r.has "Phlox, Unorthodox Doctor" .trample]) (fix := withCounters "Bear Cub" .p1p1 1),
  p "Sarek, Federation Ambassador" { field := ["Sarek, Federation Ambassador", "Bear Cub", "Savannah Lions", "Serra Angel", "Vexing Drone"] } [.wait .main2] fun r => [r.handSize 0 == 1, r.counters "Bear Cub" .p1p1 == 0],
  p "Sarek with four types" { field := ["Sarek, Federation Ambassador", "Bear Cub", "Savannah Lions", "Vexing Drone"] } [.wait .main2] fun r => [r.handSize 0 == 0],
  p "Sarek and a great federation" { field := ["Sarek, Federation Ambassador", "Bear Cub", "Savannah Lions", "Serra Angel", "Gray and Adira, Forever Joined", "Dathon, His Heart Open",
      "Species 8472", "Rok-Tahk, Budding Scientist", "Gowron, Eager for Battle"], theirs := ["Bear Cub"] } [.wait .main2]
    fun r => [r.handSize 0 == 3, r.pt "Sarek, Federation Ambassador" == some (2, 7), r.pt "Serra Angel" == some (6, 6), r.has "Serra Angel" .flying],
  p "Seven of Nine" { field := ["Seven of Nine"], hand := ["Test of Courage"], theirYard := ["Opt"] } [.cast "Test of Courage", .pick ["mode 0"], .pick ["Opt"]] fun r => [r.handSize 0 == 1, r.life 0 == 22],
  p "Spock, Always Your Friend" { hand := ["Spock, Always Your Friend"], library := ["Bear Cub", "Opt", "Stab", "Forest", "Boltwave"] } [.cast "Spock, Always Your Friend", .pick ["Opt"]]
    fun r => [inHand r "Opt" == 1, onTop r 1 == ["Boltwave"], inLibrary r "Stab" == 1, inLibrary r "Bear Cub" == 1],
  p "Spock takes nothing" { hand := ["Spock, Always Your Friend"], library := ["Bear Cub", "Opt", "Stab", "Forest", "Boltwave"] } [.cast "Spock, Always Your Friend", .pick []]
    fun r => [r.handSize 0 == 0, onTop r 1 == ["Boltwave"]],
  p "The Traveler" { field := ["The Traveler", "Bajor"], hand := ["The Traveler"] } []
    fun r => [r.pt "The Traveler" == some (6, 3), r.has "The Traveler" .reach, r.has "The Traveler" .vigilance],
  p "Vash, Freelance Archaeologist" { field := ["Vash, Freelance Archaeologist"], yard := ["Daniels, Temporal Agent", "Photosynthetic Physician"] }
    [.use "Daniels, Temporal Agent", .resolve, .use "Photosynthetic Physician"] fun r => [r.handSize 0 == 1, exiled r "Photosynthetic Physician" == 1],
  p "Vash digs" { field := ["Vash, Freelance Archaeologist"], library := ["Opt"] } (nextUpkeep ++ [.pick ["Opt"]]) fun r => [yard r "Opt" == 1],
  p "Worf, Honor-Bound Warrior" { field := ["Worf, Honor-Bound Warrior", "Fire Elemental", "Bear Cub"] } [.attack ["Worf, Honor-Bound Warrior"], .wait .main2] fun r => [r.life 1 == 18],
  p "Worf without enough power" { field := ["Worf, Honor-Bound Warrior", "Fire Elemental"] } [.attack ["Worf, Honor-Bound Warrior"], .wait .main2] fun r => [r.life 1 == 19],
  p "Worf trains" { field := ["Worf, Honor-Bound Warrior", "Goldvein Pick", "Bear Cub"] } [.use "Worf, Honor-Bound Warrior", .pick ["Goldvein Pick", "Bear Cub"]]
    fun r => [r.pt "Worf, Honor-Bound Warrior" == some (2, 2), r.tapped "Goldvein Pick", r.tapped "Bear Cub"],
  p "Year of Hell" { hand := ["Year of Hell"] } ([.cast "Year of Hell"] ++ nextMain ++ nextMain)
    fun r => [r.life 0 == 14, r.life 1 == 14, r.handSize 0 == 5, yard r "Year of Hell" == 1],
  p "Zero, Incorporeal Sensate" { hand := ["Zero, Incorporeal Sensate"], theirHand := ["Opt", "Bear Cub"] } ([.cast "Zero, Incorporeal Sensate", .pick ["Opt"]] ++ theirMain ++ [.resolve])
    (fun r => [exiled r "Opt" == 0, yard r "Opt" == 1, tappedLands r 1 == 3, r.has "Zero, Incorporeal Sensate" .lifelink]) [.wait .main1 true, .cast "Opt"],
  p "Zero takes nothing" { hand := ["Zero, Incorporeal Sensate"], theirHand := ["Opt", "Bear Cub"] } [.cast "Zero, Incorporeal Sensate", .pick []]
    fun r => [inHand r "Opt" 1 == 1, r.seenBy 0 .hand 1 == ["Opt", "Bear Cub"]] ]

def gold : List Test := first ++ second ++ third

end MTG.Test.TRK
