import MTG.Test.LorwynRulings

/-! # Scenarios for Secrets of Strixhaven: green -/

namespace MTG.Test.SOS
open MTG.Cards

private def allColors : List String := ["Plains", "Island", "Swamp", "Mountain", "Forest"]
private def growthCounter : CounterKind := .named "growth"

private def green1 : List Test := [
  p "Aberrant Manawurm" { field := ["Aberrant Manawurm"], hand := ["Opt", "Quick Study", "Bear Cub"] } [.cast "Opt", .resolve, .cast "Quick Study", .resolve, .cast "Bear Cub"]
    fun r => [r.pt "Aberrant Manawurm" == some (6, 5), r.has "Aberrant Manawurm" .trample],
  p "Additive Evolution" { hand := ["Additive Evolution"], field := ["Bear Cub"] } [.cast "Additive Evolution", .resolve, .wait .beginCombat, .pick ["Bear Cub"], .wait .main2]
    fun r => [r.pt "Fractal" == some (3, 3), r.pt "Bear Cub" == some (3, 3), r.has "Bear Cub" .vigilance],
  p "Ambitious Augmenter" { field := ["Ambitious Augmenter"], hand := ["Bear Cub", "Stab"] } [.cast "Bear Cub", .resolve, .cast "Stab", .pick ["Ambitious Augmenter"]]
    fun r => [yard r "Ambitious Augmenter" == 1, r.pt "Fractal" == some (1, 1), r.counters "Fractal" .p1p1 == 1],
  p "Ambitious Augmenter without counters" { field := ["Ambitious Augmenter"], hand := ["Stab"] } [.cast "Stab", .pick ["Ambitious Augmenter"]]
    fun r => [yard r "Ambitious Augmenter" == 1, onField r "Fractal" == 0],
  p "Burrog Barrage" { field := ["Bear Cub"], hand := ["Burrog Barrage"], theirs := ["Magnigoth Sentry"] } [.cast "Burrog Barrage", .pick ["Bear Cub"], .pick ["Magnigoth Sentry"]]
    fun r => [damageOn r "Magnigoth Sentry" == [2], r.pt "Bear Cub" == some (2, 2)],
  p "Burrog Barrage after another spell" { field := ["Bear Cub"], hand := ["Opt", "Burrog Barrage"], theirs := ["Magnigoth Sentry"] }
    [.cast "Opt", .resolve, .cast "Burrog Barrage", .pick ["Bear Cub"], .pick ["Magnigoth Sentry"]]
    fun r => [damageOn r "Magnigoth Sentry" == [3], r.pt "Bear Cub" == some (3, 2)],
  p "Burrog Barrage after a creature spell and without a victim" { field := ["Bear Cub"], hand := ["Savannah Lions", "Burrog Barrage"], theirs := ["Magnigoth Sentry"] }
    [.cast "Savannah Lions", .resolve, .cast "Burrog Barrage", .pick ["Bear Cub"], .pick []] fun r => [damageOn r "Magnigoth Sentry" == [0], r.pt "Bear Cub" == some (2, 2)],
  p "Chelonian Tackle" { field := ["Bear Cub"], hand := ["Chelonian Tackle"], theirs := ["Savannah Lions"] } [.cast "Chelonian Tackle", .pick ["Bear Cub"], .pick ["Savannah Lions"]]
    fun r => [yard r "Savannah Lions" == 1, r.pt "Bear Cub" == some (2, 12), damageOn r "Bear Cub" == [2]],
  p "Chelonian Tackle without a fight" { field := ["Bear Cub"], hand := ["Chelonian Tackle"], theirs := ["Savannah Lions"] } [.cast "Chelonian Tackle", .pick ["Bear Cub"], .pick []]
    fun r => [onField r "Savannah Lions" == 1, r.pt "Bear Cub" == some (2, 12), damageOn r "Bear Cub" == [0]],
  p "Comforting Counsel" { field := ["Comforting Counsel", "Bear Cub"], hand := ["Moment of Triumph"], theirs := ["Savannah Lions"] } [.cast "Moment of Triumph", .pick ["Bear Cub"], .resolve]
    (fun r => [r.counters "Comforting Counsel" growthCounter == 5, r.pt "Bear Cub" == some (7, 7), r.pt "Savannah Lions" == some (2, 1)])
    (fix := withCounters "Comforting Counsel" growthCounter 4),
  p "Comforting Counsel with four counters" { field := ["Comforting Counsel", "Bear Cub"], hand := ["Oracle's Restoration"] } [.cast "Oracle's Restoration", .pick ["Bear Cub"]]
    (fun r => [r.counters "Comforting Counsel" growthCounter == 4, r.pt "Bear Cub" == some (3, 3)]) (fix := withCounters "Comforting Counsel" growthCounter 3),
  p "Efflorescence" { field := ["Bear Cub"], hand := ["Efflorescence"] } [.cast "Efflorescence", .pick ["Bear Cub"]]
    fun r => [r.pt "Bear Cub" == some (4, 4), !r.has "Bear Cub" .trample, !r.has "Bear Cub" .indestructible],
  p "Efflorescence after gaining life" { field := ["Bear Cub"], hand := ["Oracle's Restoration", "Efflorescence"] }
    [.cast "Oracle's Restoration", .pick ["Bear Cub"], .resolve, .cast "Efflorescence", .pick ["Bear Cub"]]
    fun r => [r.pt "Bear Cub" == some (5, 5), r.has "Bear Cub" .trample, r.has "Bear Cub" .indestructible],
  p "Emeritus of Abundance" { hand := ["Emeritus of Abundance"], yard := ["Forest", "Opt"] } [.cast "Emeritus of Abundance", .resolve, .cast "Regrowth", .pick ["Forest"]]
    fun r => [r.pt "Emeritus of Abundance" == some (3, 4), inHand r "Forest" == 1, exiled r "Regrowth" == 0],
  p "Emeritus of Abundance attacks" { field := ["Emeritus of Abundance"] } [.attack ["Emeritus of Abundance"], .wait .endCombat]
    fun r => [exiled r "Regrowth" == 1, !r.tapped "Emeritus of Abundance", r.life 1 == 17],
  p "Emeritus of Abundance attacks with seven lands" { field := "Emeritus of Abundance" :: only ["Forest"] 7, noLands := true } [.attack ["Emeritus of Abundance"], .wait .endCombat]
    fun r => [exiled r "Regrowth" == 0],
  p "Emil, Vastlands Roamer" { field := ["Emil, Vastlands Roamer", "Titan's Grave", "Bear Cub"] } [.use "Emil, Vastlands Roamer"]
    fun r => [r.pt "Fractal" == some (6, 6), r.has "Fractal" .trample, !r.has "Bear Cub" .trample, !r.has "Emil, Vastlands Roamer" .trample],
  p "Environmental Scientist" { hand := ["Environmental Scientist"], library := ["Opt", "Titan's Grave", "Island"] } [.cast "Environmental Scientist", .yes, .pick ["Titan's Grave", "Island"]]
    fun r => [inHand r "Island" == 1, inHand r "Titan's Grave" == 0, r.handSize 0 == 1],
  p "Environmental Scientist without a search" { hand := ["Environmental Scientist"], library := ["Island"] } [.cast "Environmental Scientist", .no]
    fun r => [r.handSize 0 == 0, r.pt "Environmental Scientist" == some (2, 2)],
  p "Follow the Lumarets" { hand := ["Follow the Lumarets"], library := ["Opt", "Forest", "Bear Cub", "Stab", "Boltwave"] } [.cast "Follow the Lumarets", .pick ["Bear Cub"]]
    fun r => [inHand r "Bear Cub" == 1, r.handSize 0 == 1, onTop r 1 == ["Boltwave"], inLibrary r "Forest" == 1],
  p "Follow the Lumarets after gaining life" { hand := ["Oracle's Restoration", "Follow the Lumarets"], field := ["Bear Cub"], library := ["Swab Goblin", "Opt", "Forest", "Savannah Lions", "Stab", "Boltwave"] }
    [.cast "Oracle's Restoration", .pick ["Bear Cub"], .resolve, .cast "Follow the Lumarets", .pick ["Forest", "Savannah Lions"]]
    fun r => [inHand r "Forest" == 1, inHand r "Savannah Lions" == 1, r.handSize 0 == 3, onTop r 1 == ["Boltwave"]],
  p "Germination Practicum" { hand := ["Germination Practicum"], field := ["Bear Cub"], theirs := ["Savannah Lions"] } ([.cast "Germination Practicum"] ++ nextMain ++ [.yes])
    fun r => [r.pt "Bear Cub" == some (6, 6), r.pt "Savannah Lions" == some (2, 1), exiled r "Germination Practicum" == 1],
  p "Glorious Decay, artifact" { hand := ["Glorious Decay"], theirs := ["Goldvein Pick", "Bear Cub"] } [.cast "Glorious Decay", .pick ["mode 0"], .pick ["Goldvein Pick"]]
    fun r => [yard r "Goldvein Pick" == 1],
  p "Glorious Decay, flier" { hand := ["Glorious Decay"], theirs := ["Bear Cub", "Serra Angel"] } [.cast "Glorious Decay", .pick ["mode 1"], .pick ["Bear Cub", "Serra Angel"]]
    fun r => [yard r "Serra Angel" == 1, onField r "Bear Cub" == 1],
  p "Glorious Decay, graveyard" { hand := ["Glorious Decay"], theirYard := ["Opt", "Bear Cub"] } [.cast "Glorious Decay", .pick ["mode 2"], .pick ["Bear Cub"]]
    fun r => [exiled r "Bear Cub" == 1, r.handSize 0 == 1, yard r "Opt" == 1],
  p "Hungry Graffalon" { field := ["Hungry Graffalon"], hand := ["Eager Glyphmage", "Brazen Scourge"] } [.cast "Brazen Scourge", .resolve, .cast "Eager Glyphmage"]
    fun r => [r.pt "Hungry Graffalon" == some (4, 5), r.has "Hungry Graffalon" .reach],
  p "Infirmary Healer" { hand := ["Infirmary Healer"] } [.cast "Infirmary Healer", .resolve, .cast "Stream of Life", .num 4, .pick ["player 0"]]
    fun r => [r.pt "Infirmary Healer" == some (2, 3), r.life 0 == 24, tappedLands r == 7],
  p "Lumaret's Favor" { field := ["Bear Cub"], hand := ["Lumaret's Favor"] } [.cast "Lumaret's Favor", .pick ["Bear Cub"]] fun r => [r.pt "Bear Cub" == some (4, 6)],
  p "Lumaret's Favor after gaining life" { field := ["Bear Cub", "Savannah Lions"], hand := ["Oracle's Restoration", "Lumaret's Favor"] }
    [.cast "Oracle's Restoration", .pick ["Bear Cub"], .resolve, .cast "Lumaret's Favor", .pick ["Bear Cub"], .pick ["Savannah Lions"]]
    fun r => [r.pt "Bear Cub" == some (5, 7), r.pt "Savannah Lions" == some (4, 5)] ]

private def green2 : List Test := [
  p "Mindful Biomancer" { hand := ["Mindful Biomancer"] } [.cast "Mindful Biomancer", .resolve, .use "Mindful Biomancer", .resolve]
    fun r => [r.life 0 == 21, r.pt "Mindful Biomancer" == some (4, 4)],
  p "Mindful Biomancer once each turn" { field := ["Mindful Biomancer"] } [.use "Mindful Biomancer", .resolve, .use "Mindful Biomancer"]
    fun r => [r.game.turn == 6, r.pt "Mindful Biomancer" == some (4, 4)],
  p "Noxious Newt" { field := ["Noxious Newt"], hand := ["Oracle's Restoration"], noLands := true } [.wait .main2, .cast "Oracle's Restoration", .pick ["Noxious Newt"]]
    fun r => [r.tapped "Noxious Newt", r.pt "Noxious Newt" == some (2, 3), r.has "Noxious Newt" .deathtouch],
  p "Oracle's Restoration" { field := ["Bear Cub"], hand := ["Oracle's Restoration"] } [.cast "Oracle's Restoration", .pick ["Bear Cub"]]
    fun r => [r.pt "Bear Cub" == some (3, 3), r.handSize 0 == 1, r.life 0 == 21],
  p "Pestbrood Sloth" { field := ["Pestbrood Sloth"], hand := ["Hero's Downfall"] } [.cast "Hero's Downfall", .pick ["Pestbrood Sloth"]]
    fun r => [yard r "Pestbrood Sloth" == 1, onField r "Pest" == 2],
  p "Pestbrood Sloth blocks" { theirs := ["Pestbrood Sloth"], field := ["Serra Angel"] } [.attack ["Serra Angel"], .wait .endCombat]
    (fun r => [yard r "Serra Angel" == 1, r.count .battlefield "Pest" (some 1) == 2]) [.block [("Pestbrood Sloth", "Serra Angel")]],
  p "Planar Engineering" { hand := ["Planar Engineering"], library := ["Forest", "Island", "Swamp", "Mountain", "Titan's Grave"] }
    [.cast "Planar Engineering", .pick ["Plains", "Plains"], .pick ["Forest", "Island", "Swamp", "Mountain"]]
    fun r => [landCount r == 17, yard r "Plains" == 2, r.count .battlefield "Forest" (some 0) == 4, r.count .battlefield "Mountain" (some 0) == 4, inLibrary r "Titan's Grave" == 1, tappedLands r ≥ 6],
  p "Shopkeeper's Bane" { field := ["Shopkeeper's Bane"], theirs := ["Savannah Lions"] } [.attack ["Shopkeeper's Bane"], .num 3, .wait .endCombat]
    (fun r => [r.life 0 == 22, r.life 1 == 17]) [.block [("Savannah Lions", "Shopkeeper's Bane")]],
  p "Slumbering Trudge for 1" { hand := ["Slumbering Trudge"] } [.cast "Slumbering Trudge", .num 1]
    fun r => [r.pt "Slumbering Trudge" == some (6, 6), r.tapped "Slumbering Trudge", r.counters "Slumbering Trudge" .stun == 2],
  p "Slumbering Trudge for 3" { hand := ["Slumbering Trudge"] } [.cast "Slumbering Trudge", .num 3]
    fun r => [!r.tapped "Slumbering Trudge", r.counters "Slumbering Trudge" .stun == 0, tappedLands r == 4],
  p "Slumbering Trudge for 5" { hand := ["Slumbering Trudge"] } [.cast "Slumbering Trudge", .num 5]
    fun r => [!r.tapped "Slumbering Trudge", r.counters "Slumbering Trudge" .stun == 0],
  p "Snarl Song with one color" { hand := ["Snarl Song"], field := only ["Forest"] 6, noLands := true } [.cast "Snarl Song"]
    fun r => [onField r "Fractal" == 2, r.pt "Fractal" == some (1, 1), r.life 0 == 21],
  p "Snarl Song with five colors" { hand := ["Snarl Song"], field := "Forest" :: allColors, noLands := true } [.cast "Snarl Song"]
    fun r => [((r.named .battlefield "Fractal").map fun o => (r.game.obj o).counter .p1p1) == [5, 5], r.life 0 == 25],
  p "Studious First-Year" { hand := ["Studious First-Year"], library := ["Opt", "Island"] } [.cast "Studious First-Year", .resolve, .cast "Rampant Growth", .pick ["Island"]]
    fun r => [r.pt "Studious First-Year" == some (1, 1), landCount r == 16, tappedLands r == 4, inLibrary r "Island" == 0],
  p "Tenured Concocter" { field := ["Tenured Concocter"], theirHand := ["Giant Growth"] } [.yes]
    (fun r => [r.handSize 0 == 1, r.pt "Tenured Concocter" == some (7, 8), r.has "Tenured Concocter" .vigilance]) [.cast "Giant Growth", .pick ["Tenured Concocter"]],
  p "Tenured Concocter and your own spell" { field := ["Tenured Concocter"], hand := ["Oracle's Restoration"] } [.cast "Oracle's Restoration", .pick ["Tenured Concocter"]]
    fun r => [r.handSize 0 == 1, r.pt "Tenured Concocter" == some (7, 6)],
  p "Thornfist Striker" { field := ["Thornfist Striker", "Bear Cub"], hand := ["Moment of Triumph"], theirs := ["Savannah Lions"] } [.cast "Moment of Triumph", .pick ["Thornfist Striker"]]
    fun r => [r.pt "Bear Cub" == some (3, 2), r.has "Bear Cub" .trample, r.pt "Thornfist Striker" == some (6, 5), r.has "Thornfist Striker" .trample, !r.has "Savannah Lions" .trample],
  p "Thornfist Striker, ward" { field := ["Thornfist Striker"], theirs := ["Island"], theirHand := ["Unsummon"], noLands := true } []
    (fun r => [r.pt "Thornfist Striker" == some (3, 3), !r.has "Thornfist Striker" .trample, yard r "Unsummon" == 1]) [.cast "Unsummon", .pick ["Thornfist Striker"], .yes],
  p "Topiary Lecturer" { field := ["Topiary Lecturer", "Forest", "Forest"], hand := ["Bear Cub", "Swab Goblin", "Mindful Biomancer"], noLands := true }
    [.cast "Bear Cub", .resolve, .cast "Mindful Biomancer"] fun r => [r.pt "Topiary Lecturer" == some (2, 3), r.tapped "Topiary Lecturer", onField r "Mindful Biomancer" == 1],
  p "Vastlands Scavenger" { hand := ["Vastlands Scavenger"], library := ["Opt", "Serra Angel", "Forest", "Bear Cub", "Stab", "Stab", "Stab", "Savannah Lions"] }
    [.cast "Vastlands Scavenger", .resolve, .wait .main2, .cast "Bind to Life", .pick ["Serra Angel"]]
    fun r => [r.pt "Vastlands Scavenger" == some (4, 4), r.has "Vastlands Scavenger" .deathtouch, onField r "Serra Angel" == 1, yard r "Bear Cub" == 1, (r.game.player 0).graveyard.length == 6,
      onTop r 1 == ["Savannah Lions"]],
  p "Wild Hypothesis" { hand := ["Wild Hypothesis"], library := ["Opt", "Stab"] } [.cast "Wild Hypothesis", .num 3, .pick ["Stab"]]
    fun r => [r.pt "Fractal" == some (3, 3), yard r "Stab" == 1, onTop r 1 == ["Opt"], tappedLands r == 4],
  p "Wildgrowth Archaic with five colors" { hand := ["Wildgrowth Archaic"], field := allColors ++ ["Plains"], noLands := true } [.cast "Wildgrowth Archaic"]
    fun r => [onField r "Wildgrowth Archaic" == 1, r.has "Wildgrowth Archaic" .reach, r.has "Wildgrowth Archaic" .trample],
  p "Wildgrowth Archaic with one color" { hand := ["Wildgrowth Archaic"], field := only ["Forest"] 2, noLands := true } [.cast "Wildgrowth Archaic"]
    fun r => [r.pt "Wildgrowth Archaic" == some (1, 1)],
  p "Wildgrowth Archaic and other creature spells" { hand := ["Wildgrowth Archaic", "Boros Charm", "Bear Cub", "Savannah Lions"], field := only ["Forest"] 4 ++ ["Mountain", "Plains"], noLands := true }
    [.cast "Wildgrowth Archaic", .resolve, .cast "Bear Cub", .resolve, .cast "Savannah Lions"]
    fun r => [r.counters "Savannah Lions" .p1p1 == 1, r.counters "Bear Cub" .p1p1 ≥ 1, r.counters "Bear Cub" .p1p1 ≤ 2],
  p "Zimone's Experiment" { hand := ["Zimone's Experiment"], library := ["Opt", "Titan's Grave", "Serra Angel", "Bear Cub", "Stab", "Boltwave"] }
    [.cast "Zimone's Experiment", .pick ["Titan's Grave", "Serra Angel"]]
    fun r => [onField r "Titan's Grave" == 1, r.tapped "Titan's Grave", inHand r "Serra Angel" == 1, inLibrary r "Bear Cub" == 1, onTop r 1 == ["Boltwave"]] ]

def green : List Test := green1 ++ green2

end MTG.Test.SOS
