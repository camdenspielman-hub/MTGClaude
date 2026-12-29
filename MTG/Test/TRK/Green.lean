import MTG.Test.TRK.Helpers

/-! # Scenarios for Star Trek: green cards -/

namespace MTG.Test.TRK
open MTG.Cards

private def first : List Test := [
  p "Adversary by Algorithm" { hand := ["Adversary by Algorithm"] } [.cast "Adversary by Algorithm"] fun r => [r.pt "Illusion" == some (3, 3), isType r "Illusion" .artifact],
  p "Adversary by Algorithm, beam me up" { field := ["Bear Cub"], yard := ["Adversary by Algorithm"] } [.cast "Adversary by Algorithm", .pick ["Bear Cub"]]
    fun r => [onField r "Illusion" == 1, inHand r "Bear Cub" == 1, exiled r "Adversary by Algorithm" == 1, tappedLands r == 4],
  p "Amok Time" { field := ["Bear Cub"], hand := ["Amok Time"], theirs := ["Savannah Lions"] } [.cast "Amok Time", .pick ["Bear Cub"], .pick ["Savannah Lions"]]
    fun r => [yard r "Bear Cub" == 1, yard r "Savannah Lions" == 1],
  p "Amok Time goes on" { field := ["Bear Cub"], hand := ["Amok Time"], yard := ["Serra Angel"], theirs := ["Savannah Lions"] }
    ([.cast "Amok Time", .pick ["Bear Cub"], .pick []] ++ nextMain ++ nextMain ++ [.pick ["Serra Angel"]])
    fun r => [onField r "Bear Cub" == 1, r.life 0 == 23, inHand r "Serra Angel" == 1, yard r "Amok Time" == 1],
  p "Astute Terraformer" { field := ["Astute Terraformer"] } [.use "Astute Terraformer"] fun r => [r.pt "Astute Terraformer" == some (4, 4), tappedLands r == 1],
  p "Astute Terraformer, once each turn" { field := ["Astute Terraformer"] } [.use "Astute Terraformer", .resolve, .use "Astute Terraformer"]
    fun r => [r.pt "Astute Terraformer" == some (4, 4), r.game.turn == 6],
  p "Branching Timeline" { hand := ["Branching Timeline"], library := ["Bear Cub", "Opt", "Forest", "Goldvein Pick", "Stab", "Serra Angel"] } [.cast "Branching Timeline"]
    fun r => [r.tapped "Bear Cub", r.tapped "Goldvein Pick", landCount r == 16, tappedLands r == 9, inLibrary r "Opt" == 1, inLibrary r "Stab" == 1, onTop r 1 == ["Serra Angel"]],
  p "Captain Jonathan Archer" { hand := ["Captain Jonathan Archer"] } [.cast "Captain Jonathan Archer"] fun r => [r.pt "Porthos" == some (1, 1), hasType r "Porthos" .dog],
  p "Captain Jonathan Archer's Federation" { field := ["Captain Jonathan Archer", "Bear Cub", "Free Borg Revolutionaries"] } [.use "Captain Jonathan Archer", .pick ["Bear Cub"]]
    fun r => [r.pt "Bear Cub" == some (5, 5), r.tapped "Captain Jonathan Archer", tappedLands r == 1],
  p "Captain Kathryn Janeway" { hand := ["Captain Kathryn Janeway"], library := ["Forest", "Opt"] } [.cast "Captain Kathryn Janeway"]
    fun r => [inHand r "Forest" == 1, r.pt "Captain Kathryn Janeway" == some (2, 3)],
  p "Captain Kathryn Janeway and another creature" { field := ["Captain Kathryn Janeway"], hand := ["Bear Cub", "Forest", "Island"], library := ["Opt", "Stab"] }
    [.play "Forest", .play "Island", .cast "Bear Cub", .yes] fun r => [landCount r == 17, r.pt "Bear Cub" == some (3, 3), yard r "Opt" == 1, r.game.turn == 5],
  p "Captain Pike, Fullness of Time" { field := ["Captain Pike, Fullness of Time"], library := ["Bajor", "Opt"] } [.play "Bajor"]
    fun r => [r.pt "Captain Pike, Fullness of Time" == some (6, 6), onField r "Bajor" == 1, (r.seenBy 0 .library 0).head? == some "Opt"],
  p "Captain Pike plays only lands" { field := ["Captain Pike, Fullness of Time"], library := ["Bear Cub"] } [.cast "Bear Cub"] fun r => [r.game.turn == 7],
  p "Cold-Blooded Crew" { field := ["Fire Elemental"], hand := ["Cold-Blooded Crew"], theirs := ["Bear Cub", "Serra Angel"] } [.cast "Cold-Blooded Crew", .pick ["Fire Elemental"]]
    fun r => [r.pt "Fire Elemental" == some (7, 6), !canBlock r "Bear Cub" "Cold-Blooded Crew", canBlock r "Serra Angel" "Cold-Blooded Crew"],
  p "Cold-Blooded Crew, landcycling" { hand := ["Cold-Blooded Crew"], library := ["Opt", "Forest"] } [.use "Cold-Blooded Crew", .pick ["Forest"]] fun r => [inHand r "Forest" == 1],
  p "Common Goal" { field := ["Bear Cub", "Savannah Lions", "Fire Elemental"], hand := ["Common Goal"], theirs := ["Serra Angel"] }
    [.cast "Common Goal", .pick ["Bear Cub", "Savannah Lions"], .pick ["Serra Angel"]] fun r => [yard r "Serra Angel" == 1],
  p "Common Goal with one creature" { field := ["Bear Cub", "Savannah Lions"], hand := ["Common Goal"], theirs := ["Serra Angel"] }
    [.cast "Common Goal", .pick ["Bear Cub"], .pick ["Serra Angel"]] fun r => [damageOn r "Serra Angel" == [2]],
  p "Culber and Stamets, counter" { field := ["Bear Cub"], hand := ["Culber and Stamets, Star-Crossed"] } [.cast "Culber and Stamets, Star-Crossed", .pick ["mode 0"], .pick ["Bear Cub"]]
    fun r => [r.pt "Bear Cub" == some (3, 3)],
  p "Culber and Stamets, mana" { field := only ["Forest"] 4, hand := ["Culber and Stamets, Star-Crossed", "Boltwave"], noLands := true }
    [.cast "Culber and Stamets, Star-Crossed", .pick ["mode 1"], .pick ["red"], .resolve, .cast "Boltwave"] fun r => [r.life 1 == 17],
  p "Dathon and Picard at El-Adrel, arms wide" { field := ["Bear Cub"], hand := ["Dathon and Picard at El-Adrel"] } [.cast "Dathon and Picard at El-Adrel", .pick ["mode 0"], .pick ["Bear Cub"]]
    fun r => [r.pt "Bear Cub" == some (5, 5), r.has "Bear Cub" .trample],
  p "Dathon and Picard at El-Adrel, walls fell" { hand := ["Dathon and Picard at El-Adrel"], theirs := ["Goldvein Pick", "Phyrexian Arena"] } [.cast "Dathon and Picard at El-Adrel", .pick ["mode 1"]]
    (fun r => [yard r "Phyrexian Arena" == 1, onField r "Goldvein Pick" == 1]) [.pick ["Phyrexian Arena"]],
  p "David and Carol Marcus, Creators" { hand := ["David and Carol Marcus, Creators"] } [.cast "David and Carol Marcus, Creators"]
    fun r => [onField r "New Planet" == 1, r.tapped "New Planet", isType r "New Planet" .land],
  p "Dominion Assault Force, exile" { hand := ["Dominion Assault Force"], theirYard := ["Opt"] } [.cast "Dominion Assault Force", .pick ["mode 0"], .pick ["Opt"]]
    fun r => [exiled r "Opt" == 1, r.has "Dominion Assault Force" .vigilance],
  p "Dominion Assault Force, surveil" { hand := ["Dominion Assault Force"], library := ["Opt"] } [.cast "Dominion Assault Force", .pick ["mode 1"], .pick ["Opt"]] fun r => [yard r "Opt" == 1],
  p "Dominion Supervisor" { field := ["Bear Cub", "Savannah Lions"], hand := ["Dominion Supervisor"] } [.cast "Dominion Supervisor", .pick ["Bear Cub"]]
    fun r => [r.has "Bear Cub" .trample, !r.has "Savannah Lions" .trample, r.pt "Bear Cub" == some (3, 3)],
  p "Dr. Joseph M'Benga" { field := ["Dr. Joseph M'Benga", "Bear Cub", "Savannah Lions"], hand := ["Pure Energy"], theirs := ["Serra Angel"] } [.cast "Pure Energy", .pick ["Bear Cub", "Serra Angel"]]
    fun r => [r.counters "Bear Cub" .p1p1 == 2, r.counters "Serra Angel" .p1p1 == 1, r.has "Bear Cub" .hexproof, !r.has "Savannah Lions" .hexproof, !r.has "Serra Angel" .hexproof],
  p "Dr. Joseph M'Benga and somebody else's stun" { field := ["Dr. Joseph M'Benga"], theirHand := ["Set Phasers to . . ."] } []
    (fun r => [r.counters "Dr. Joseph M'Benga" .stun == 1, !r.has "Dr. Joseph M'Benga" .hexproof]) [.cast "Set Phasers to . . .", .pick ["mode 0"], .pick ["Dr. Joseph M'Benga"]],
  p "Dr. Leonard \"Bones\" McCoy, a card" { hand := ["Dr. Leonard \"Bones\" McCoy"], yard := ["Bear Cub", "Emergency Medical Hologram", "Opt"] }
    [.cast "Dr. Leonard \"Bones\" McCoy", .pick ["mode 0"], .pick ["Bear Cub"]] fun r => [inHand r "Bear Cub" == 1],
  cant <| p "Dr. Leonard \"Bones\" McCoy and another doctor" { hand := ["Dr. Leonard \"Bones\" McCoy"], yard := ["Bear Cub", "Emergency Medical Hologram"] }
    [.cast "Dr. Leonard \"Bones\" McCoy", .pick ["mode 0"], .pick ["Emergency Medical Hologram"]] fun r => [yard r "Emergency Medical Hologram" == 1],
  p "Dr. Leonard \"Bones\" McCoy, a creature" { field := ["Bear Cub"], hand := ["Dr. Leonard \"Bones\" McCoy", "Stab"] }
    [.cast "Dr. Leonard \"Bones\" McCoy", .pick ["mode 1"], .pick ["Bear Cub"], .resolve, .cast "Stab", .pick ["Bear Cub"], .resolve, .wait .endStep]
    fun r => [r.pt "Bear Cub" == some (3, 3)] ]

private def second : List Test := [
  p "Final Frontier" { hand := ["Final Frontier"], library := ["Opt", "Bajor", "Evolving Wilds"] } [.cast "Final Frontier", .pick ["Bajor"]] fun r => [r.tapped "Bajor", r.life 0 == 21],
  p "Final Frontier, beam me up" { field := ["Bear Cub"], yard := ["Final Frontier"], library := ["Forest"] } [.cast "Final Frontier", .pick ["Bear Cub"], .pick ["Forest"]]
    fun r => [landCount r == 16, inHand r "Bear Cub" == 1, exiled r "Final Frontier" == 1],
  p "First Contact" { hand := ["First Contact"], library := ["Opt", "Bear Cub", "Forest", "Stab"] } [.cast "First Contact", .yes, .pick ["Bear Cub"]]
    fun r => [inHand r "Bear Cub" == 1, yard r "Opt" == 1, yard r "Forest" == 1, yard r "Stab" == 1, r.life 0 == 22],
  p "First Contact, the second spell" { hand := ["Savannah Lions", "First Contact"], library := ["Opt", "Bear Cub", "Forest", "Stab"] } [.cast "Savannah Lions", .resolve, .cast "First Contact", .no]
    fun r => [yard r "Bear Cub" == 1, r.life 0 == 20],
  p "Genesis Device" { hand := ["Genesis Device"], library := ["Opt", "Vulcan"] } [.cast "Genesis Device", .pick ["Vulcan"]] fun r => [r.tapped "Vulcan"],
  p "Genesis Device creates" { field := ["Genesis Device"], library := ["Opt", "Vulcan", "Bajor", "Evolving Wilds"] }
    [.use "Genesis Device", .pick ["Plains", "Plains"], .pick ["Vulcan", "Evolving Wilds"]]
    fun r => [yard r "Genesis Device" == 1, yard r "Plains" == 2, r.tapped "Vulcan", r.tapped "Evolving Wilds", landCount r == 15, inLibrary r "Bajor" == 1],
  p "Holo-Engineer" { hand := ["Holo-Engineer", "Dragon Fodder"] } [.cast "Holo-Engineer", .resolve, .cast "Dragon Fodder"] fun r => [onField r "Illusion" == 3, onField r "Goblin" == 0],
  p "Holo-Engineer and somebody else's tokens" { field := ["Holo-Engineer"], theirHand := ["Resolute Reinforcements"] } [] (fun r => [onField r "Soldier" == 1]) [.cast "Resolute Reinforcements"],
  p "Hologram Stalker" { hand := ["Hologram Stalker"], yard := ["Bear Cub", "Opt"] } [.cast "Hologram Stalker", .pick ["Bear Cub"]] fun r => [inHand r "Bear Cub" == 1, onField r "Illusion" == 1],
  p "Hologram Stalker, once each turn" { field := ["Hologram Stalker", "Bear Cub", "Savannah Lions"], yard := ["Open Communications", "Boarding Action"] }
    [.cast "Open Communications", .pick ["Bear Cub"], .resolve, .cast "Boarding Action", .pick ["Savannah Lions"]] fun r => [onField r "Illusion" == 1, onField r "Klingon Warrior" == 1],
  p "I'm a Doctor, Not a . . ." { field := ["Bear Cub"], hand := ["I'm a Doctor, Not a . . ."] } [.cast "I'm a Doctor, Not a . . .", .pick ["Bear Cub"]]
    (fun r => [r.pt "Bear Cub" == some (4, 4), !r.tapped "Bear Cub", hasType r "Bear Cub" .doctor, !hasType r "Bear Cub" .bear]) (fix := tappedAtFirst "Bear Cub"),
  p "Jadzia Dax, Living Legacy" { field := ["Jadzia Dax, Living Legacy"], hand := ["Gnarlback Rhino"], noLands := true } (nextMain ++ [.resolve, .cast "Gnarlback Rhino"])
    (fun r => [r.pt "Jadzia Dax, Living Legacy" == some (4, 5), onField r "Gnarlback Rhino" == 1]) (fix := withCounters "Jadzia Dax, Living Legacy" .p1p1 3),
  p "Jadzia Dax from hand" { field := ["Bear Cub"], hand := ["Jadzia Dax, Living Legacy"] } [.use "Jadzia Dax, Living Legacy", .pick ["Bear Cub"]]
    fun r => [r.pt "Bear Cub" == some (4, 4), yard r "Jadzia Dax, Living Legacy" == 1],
  p "Jake Sisko, War Correspondent" { field := ["Jake Sisko, War Correspondent"], hand := ["Forest"] } [.play "Forest"] fun r => [r.life 0 == 21, onField r "Clue" == 0],
  p "Jake Sisko, the second land" { field := ["Jake Sisko, War Correspondent"], hand := ["Forest", "Final Frontier"], library := ["Island"] } [.play "Forest", .resolve, .cast "Final Frontier", .pick ["Island"]]
    fun r => [r.life 0 == 22, onField r "Clue" == 1],
  p "MACO Strike Team" { field := ["MACO Strike Team", "Bear Cub"], theirHand := ["Unsummon"] } [] (fun r => [inHand r "Bear Cub" == 1, onField r "Officer" == 1, r.tapped "Officer"])
    [.cast "Unsummon", .pick ["Bear Cub"]],
  p "MACO Strike Team and your own spell" { field := ["MACO Strike Team", "Bear Cub"], hand := ["Unsummon"] } [.cast "Unsummon", .pick ["Bear Cub"]] fun r => [onField r "Officer" == 0],
  p "MACO Strike Team and a card" { field := ["MACO Strike Team"], yard := ["Bear Cub"], theirHand := ["Test of Courage"] } []
    (fun r => [exiled r "Bear Cub" == 1, onField r "Officer" == 0]) [.cast "Test of Courage", .pick ["mode 0"], .pick ["Bear Cub"]],
  p "Moopsy" { field := ["Moopsy"], theirs := ["Serra Angel"] } [.use "Moopsy"] fun r => [r.has "Moopsy" .reach, r.has "Moopsy" .deathtouch, tappedLands r == 2],
  p "Mugato" { hand := ["Mugato"] } [.cast "Mugato"] fun r => [r.pt "Mugato" == some (6, 6), r.has "Mugato" .reach, r.has "Mugato" .vigilance, r.has "Mugato" .deathtouch],
  p "Neelix, Moral Support" { hand := ["Neelix, Moral Support", "Moment of Triumph"] } [.cast "Neelix, Moral Support", .resolve, .cast "Moment of Triumph"]
    fun r => [onField r "Food" == 1, r.counters "Neelix, Moral Support" .p1p1 == 1],
  p "Photosynthetic Physician" { yard := ["Photosynthetic Physician"], field := ["Photosynthetic Physician"] } [.use "Photosynthetic Physician"]
    fun r => [onField r "Officer" == 1, exiled r "Photosynthetic Physician" == 1, r.has "Photosynthetic Physician" .reach],
  p "Rok-Tahk, Budding Scientist" { field := ["Rok-Tahk, Budding Scientist", "Bear Cub"], hand := ["Magnigoth Sentry"], noLands := true } [.cast "Magnigoth Sentry"]
    fun r => [onField r "Magnigoth Sentry" == 1, r.tapped "Bear Cub", r.tapped "Rok-Tahk, Budding Scientist"],
  p "Rok-Tahk brings Murf" { hand := ["Rok-Tahk, Budding Scientist"] } [.cast "Rok-Tahk, Budding Scientist"] fun r => [r.pt "Murf" == some (0, 1), r.has "Murf" .indestructible],
  p "Saru, Unthreatened" { field := ["Bear Cub"], hand := ["Saru, Unthreatened"], theirHand := ["Hero's Downfall"] } (theirMain ++ [.cast "Saru, Unthreatened", .pick ["Bear Cub"]])
    (fun r => [onField r "Bear Cub" == 1, yard r "Hero's Downfall" == 1, r.has "Bear Cub" .hexproof]) [.wait .main1 true, .cast "Hero's Downfall", .pick ["Bear Cub"]],
  p "Saurian Explorer" { field := ["Saurian Explorer"] } [.use "Saurian Explorer"] fun r => [onField r "New Planet" == 1, r.pt "Saurian Explorer" == some (6, 5), tappedLands r == 7] ]

private def third : List Test := [
  p "Species 8472" { hand := ["Species 8472"], theirs := ["Diamond Mare", "Bear Cub"] } [.cast "Species 8472"]
    fun r => [r.life 0 == 25, !canBlock r "Diamond Mare" "Species 8472", canBlock r "Bear Cub" "Species 8472"],
  cant <| p "Species 8472 and an artifact's ability" { field := ["Species 8472", "Bear Cub"], theirs := ["Goblin Firebomb"] } [] (fun r => [onField r "Species 8472" == 1, yard r "Goblin Firebomb" == 1])
    [.use "Goblin Firebomb", .pick ["Species 8472"]],
  p "Species 8472 and a spell" { field := ["Species 8472"], theirHand := ["Hero's Downfall"] } [] (fun r => [yard r "Species 8472" == 1]) [.cast "Hero's Downfall", .pick ["Species 8472"]],
  p "Stable Wormhole" { field := ["Stable Wormhole", "Bear Cub", "Savannah Lions"] } [.attack ["Bear Cub", "Savannah Lions"], .wait .main2] fun r => [onField r "New Planet" == 1, r.tapped "New Planet"],
  p "Support Mission" { field := ["Support Mission"], hand := ["Bear Cub"], theirHand := ["Resolute Reinforcements"] } [.cast "Bear Cub"]
    (fun r => [r.pt "Bear Cub" == some (3, 3), r.counters "Support Mission" quest == 1, r.pt "Soldier" == some (1, 1)]) [.once "Bear Cub", .cast "Resolute Reinforcements"],
  p "Support Mission, the fifth counter" { field := ["Support Mission"], hand := ["Bear Cub"] } [.cast "Bear Cub"]
    (fun r => [r.pt "Bear Cub" == some (4, 4), r.counters "Support Mission" quest == 5]) (fix := withCounters "Support Mission" quest 4),
  p "Sylvia Tilly, Joy of Discovery" { hand := ["Sylvia Tilly, Joy of Discovery"], library := ["Opt", "Stab"] }
    [.cast "Sylvia Tilly, Joy of Discovery", .pick ["Opt", "Stab"], .resolve, .yes, .pick ["Opt"], .pick ["Sylvia Tilly, Joy of Discovery"], .wait .main2]
    fun r => [exiled r "Opt" == 1, yard r "Stab" == 1, r.pt "Sylvia Tilly, Joy of Discovery" == some (3, 3), tappedLands r == 4],
  p "Sylvia Tilly doesn't pay" { field := ["Sylvia Tilly, Joy of Discovery"], yard := ["Opt"] } [.no, .wait .main2] fun r => [yard r "Opt" == 1, r.pt "Sylvia Tilly, Joy of Discovery" == some (2, 2)],
  p "Syndicate Liquidators" { field := ["Syndicate Liquidators", "Bear Cub"], hand := ["Forest"] } [.play "Forest", .pick ["Bear Cub"]] fun r => [r.pt "Bear Cub" == some (4, 4), r.has "Syndicate Liquidators" .trample],
  p "Temporal Conqueror" { hand := ["Temporal Conqueror"], library := ["Opt", "Forest", "Stab"] } [.cast "Temporal Conqueror"] fun r => [inHand r "Forest" == 1, yard r "Opt" == 1, onField r "Treasure" == 0],
  p "Temporal Conqueror finds no land" { hand := ["Temporal Conqueror"], library := ["Opt", "Bear Cub", "Stab"] } [.cast "Temporal Conqueror"] fun r => [yard r "Bear Cub" == 1, onField r "Treasure" == 1],
  p "Test of Courage, exile" { hand := ["Test of Courage"], theirYard := ["Opt"] } [.cast "Test of Courage", .pick ["mode 0"], .pick ["Opt"]] fun r => [exiled r "Opt" == 1, r.life 0 == 22],
  p "Test of Courage, destroy" { hand := ["Test of Courage"], theirs := ["Phyrexian Arena", "Gilded Lotus"] } [.cast "Test of Courage", .pick ["mode 1"], .pick ["Phyrexian Arena"]]
    fun r => [yard r "Phyrexian Arena" == 1],
  cant <| p "Test of Courage and an expensive artifact" { hand := ["Test of Courage"], theirs := ["Phyrexian Arena", "Gilded Lotus"] } [.cast "Test of Courage", .pick ["mode 1"], .pick ["Gilded Lotus"]]
    fun r => [onField r "Gilded Lotus" == 1],
  p "U.S.S. Discovery, at Black Alert" { hand := ["U.S.S. Discovery, at Black Alert"], library := ["Darksteel Colossus", "Forest", "Bear Cub", "Opt"] }
    [.cast "U.S.S. Discovery, at Black Alert", .yes] fun r => [onField r "Bear Cub" == 1, inLibrary r "Darksteel Colossus" == 1, onTop r 1 == ["Opt"]],
  p "U.S.S. Discovery attacks" { field := ["U.S.S. Discovery, at Black Alert"], library := ["Bear Cub"] } [.attack ["U.S.S. Discovery, at Black Alert"], .yes, .wait .main2]
    (fun r => [onField r "Bear Cub" == 1, r.life 1 == 15, r.has "U.S.S. Discovery, at Black Alert" .flying]) (fix := charged "U.S.S. Discovery, at Black Alert" 6),
  p "U.S.S. Voyager, Lone Wanderer" { hand := ["U.S.S. Voyager, Lone Wanderer"], library := ["Opt", "Bajor", "Stab", "Vulcan", "Bear Cub"] } [.cast "U.S.S. Voyager, Lone Wanderer"]
    fun r => [r.tapped "Bajor", r.tapped "Vulcan", onTop r 1 == ["Bear Cub"], inLibrary r "Stab" == 1],
  p "U.S.S. Voyager attacks" { field := ["U.S.S. Voyager, Lone Wanderer"] } [.attack ["U.S.S. Voyager, Lone Wanderer"], .wait .main2]
    (fun r => [r.life 1 == 17, !r.tapped "U.S.S. Voyager, Lone Wanderer", r.has "U.S.S. Voyager, Lone Wanderer" .flying]) (fix := charged "U.S.S. Voyager, Lone Wanderer" 8),
  p "Warp Speed" { hand := ["Warp Speed", "Vulcan"], library := ["Opt", "Bajor"] } [.cast "Warp Speed", .pick ["Bajor"], .resolve, .play "Bajor"]
    fun r => [!r.tapped "Bajor", onField r "Bajor" == 1, r.life 0 == 21, inHand r "Vulcan" == 1],
  p "Warp Speed and lands put onto the battlefield" { field := ["Warp Speed"], hand := ["Final Frontier"], library := ["Forest"] } [.cast "Final Frontier", .pick ["Forest"]]
    fun r => [landCount r == 16, tappedLands r == 3],
  p "Warp Speed, cards" { field := ["Warp Speed"] } [.use "Warp Speed"] fun r => [r.handSize 0 == 2, yard r "Warp Speed" == 1, tappedLands r == 4],
  p "Xenobotanist" { field := ["Xenobotanist"], hand := ["Starfleet Security"], noLands := true } [.cast "Starfleet Security"] fun r => [onField r "Starfleet Security" == 1, r.pt "Xenobotanist" == some (1, 3)],
  p "Xindi Surveyors" { field := ["Xindi Surveyors"], hand := ["Forest"] } [.play "Forest"] fun r => [r.pt "Xindi Surveyors" == some (4, 3)] ]

def green : List Test := first ++ second ++ third

end MTG.Test.TRK
