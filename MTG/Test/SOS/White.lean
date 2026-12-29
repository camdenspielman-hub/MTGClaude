import MTG.Test.LorwynRulings

/-! # Scenarios for Secrets of Strixhaven: white -/

namespace MTG.Test.SOS
open MTG.Cards

/-- Take away one of a permanent's abilities, so that a script uses another one that makes mana. -/
def withoutAbility (n : String) (i : Nat) (g : Game) : Game :=
  g.battlefield.foldl (init := g) fun g o =>
    if (g.obj o).card.name == n then g.modifyObj o fun ob =>
      { ob with card := { ob.card with front := { ob.card.front with abilities := ob.card.front.abilities.eraseIdx i } } } else g

private def white1 : List Test := [
  p "Ajani's Response for less" { field := only ["Plains"] 2, hand := ["Ajani's Response"], theirs := ["Bear Cub"], noLands := true }
    [.cast "Ajani's Response", .pick ["Bear Cub"]] (fun r => [yard r "Bear Cub" == 1, tappedLands r == 2]) (fix := tappedAtFirst "Bear Cub"),
  p "Ajani's Response at full price" { hand := ["Ajani's Response"], theirs := ["Bear Cub", "Savannah Lions"] }
    [.cast "Ajani's Response", .pick ["Bear Cub"]] (fun r => [yard r "Bear Cub" == 1, tappedLands r == 5]) (fix := tappedAtFirst "Savannah Lions"),
  p "Antiquities on the Loose from hand" { hand := ["Antiquities on the Loose"] } [.cast "Antiquities on the Loose"]
    fun r => [onField r "Spirit" == 2, r.pt "Spirit" == some (2, 2), yard r "Antiquities on the Loose" == 1],
  p "Antiquities on the Loose with flashback" { yard := ["Antiquities on the Loose"], field := ["Stone Docent", "Bear Cub"], theirs := ["Summoned Dromedary"] }
    [.cast "Antiquities on the Loose"]
    fun r => [onField r "Spirit" == 2, r.pt "Spirit" == some (3, 3), r.pt "Stone Docent" == some (4, 2), r.pt "Bear Cub" == some (2, 2),
      r.pt "Summoned Dromedary" == some (4, 3), exiled r "Antiquities on the Loose" == 1, tappedLands r == 6],
  p "Ascendant Dustspeaker" { field := ["Bear Cub"], hand := ["Ascendant Dustspeaker"], theirYard := ["Opt", "Stab"] }
    [.cast "Ascendant Dustspeaker", .pick ["Bear Cub"], .resolve, .wait .beginCombat, .pick ["Stab"], .wait .main2]
    fun r => [r.pt "Bear Cub" == some (3, 3), r.pt "Ascendant Dustspeaker" == some (3, 4), r.has "Ascendant Dustspeaker" .flying, exiled r "Stab" == 1, yard r "Opt" == 1],
  p "Ascendant Dustspeaker alone" { hand := ["Ascendant Dustspeaker"], theirs := ["Bear Cub"], theirYard := ["Opt"] }
    [.cast "Ascendant Dustspeaker", .resolve, .wait .beginCombat, .pick [], .wait .main2]
    fun r => [r.pt "Ascendant Dustspeaker" == some (3, 4), r.pt "Bear Cub" == some (2, 2), yard r "Opt" == 1],
  p "Daydream" { field := ["Bear Cub"], hand := ["Daydream"] } [.cast "Daydream", .pick ["Bear Cub"]]
    (fun r => [r.pt "Bear Cub" == some (3, 3), !r.tapped "Bear Cub", yard r "Daydream" == 1]) (fix := tappedAtFirst "Bear Cub"),
  p "Daydream with flashback" { field := ["Elite Interceptor"], yard := ["Daydream"] } [.cast "Daydream", .pick ["Elite Interceptor"]]
    fun r => [r.pt "Elite Interceptor" == some (2, 3), exiled r "Rejoinder" == 1, exiled r "Daydream" == 1, tappedLands r == 3],
  p "Dig Site Inventory" { field := ["Bear Cub"], hand := ["Dig Site Inventory"] }
    [.cast "Dig Site Inventory", .pick ["Bear Cub"], .resolve, .cast "Dig Site Inventory", .pick ["Bear Cub"], .resolve, .attack ["Bear Cub"], .wait .endCombat]
    fun r => [r.life 1 == 16, !r.tapped "Bear Cub", r.counters "Bear Cub" .p1p1 == 2, exiled r "Dig Site Inventory" == 1, tappedLands r == 2],
  p "Eager Glyphmage" { hand := ["Eager Glyphmage"] } [.cast "Eager Glyphmage"]
    fun r => [r.pt "Eager Glyphmage" == some (3, 3), r.pt "Inkling" == some (1, 1), r.has "Inkling" .flying, hasType r "Inkling" .inkling],
  p "Elite Interceptor taps" { hand := ["Elite Interceptor"], theirs := ["Bear Cub"] }
    [.cast "Elite Interceptor", .resolve, .cast "Rejoinder", .pick ["Bear Cub"], .yes, .pick ["tap"]]
    fun r => [r.pt "Elite Interceptor" == some (1, 2), r.tapped "Bear Cub", r.handSize 0 == 1, exiled r "Rejoinder" == 0, tappedLands r == 3],
  p "Rejoinder untaps" { hand := ["Elite Interceptor"], field := ["Bear Cub"] }
    [.cast "Elite Interceptor", .resolve, .cast "Rejoinder", .pick ["Bear Cub"], .yes, .pick ["untap"]]
    (fun r => [!r.tapped "Bear Cub", r.handSize 0 == 1]) (fix := tappedAtFirst "Bear Cub"),
  p "Rejoinder does neither" { hand := ["Elite Interceptor"], theirs := ["Bear Cub"] }
    [.cast "Elite Interceptor", .resolve, .cast "Rejoinder", .pick ["Bear Cub"], .no] fun r => [!r.tapped "Bear Cub", r.handSize 0 == 1],
  { p "Elite Interceptor is prepared only once" { hand := ["Elite Interceptor"], theirs := ["Bear Cub"] }
      [.cast "Elite Interceptor", .resolve, .cast "Rejoinder", .pick ["Bear Cub"], .no, .resolve, .cast "Rejoinder"] fun r => [exiled r "Rejoinder" == 0] with unfinished := true },
  p "Emeritus of Truce when they have more creatures" { hand := ["Emeritus of Truce"], theirs := ["Serra Angel"] }
    [.cast "Emeritus of Truce", .pick ["player 1"], .resolve, .cast "Swords to Plowshares", .pick ["Serra Angel"]]
    fun r => [r.count .battlefield "Inkling" (some 1) == 1, exiled r "Serra Angel" == 1, r.life 1 == 24, exiled r "Swords to Plowshares" == 0],
  p "Emeritus of Truce when you don't have fewer" { hand := ["Emeritus of Truce"], theirs := ["Serra Angel", "Bear Cub"] }
    [.cast "Emeritus of Truce", .pick ["player 0"]]
    fun r => [r.count .battlefield "Inkling" (some 0) == 1, exiled r "Swords to Plowshares" == 0],
  p "Ennis, Debate Moderator" { field := ["Bear Cub"], hand := ["Ennis, Debate Moderator"] }
    [.cast "Ennis, Debate Moderator", .pick ["Bear Cub"], .resolve, .wait .endStep, .resolve]
    fun r => [onField r "Bear Cub" == 1, r.pt "Ennis, Debate Moderator" == some (2, 2)],
  p "Ennis, Debate Moderator exiles until the end step" { field := ["Bear Cub"], hand := ["Ennis, Debate Moderator"] }
    [.cast "Ennis, Debate Moderator", .pick ["Bear Cub"]] fun r => [exiled r "Bear Cub" == 1, r.pt "Ennis, Debate Moderator" == some (1, 1)],
  p "Ennis, Debate Moderator without an exile" { field := ["Bear Cub"], hand := ["Ennis, Debate Moderator"] }
    [.cast "Ennis, Debate Moderator", .pick [], .resolve, .wait .endStep, .resolve]
    fun r => [onField r "Bear Cub" == 1, r.pt "Ennis, Debate Moderator" == some (1, 1)],
  p "Erode" { hand := ["Erode"], theirs := ["Bear Cub"], theirLibrary := ["Opt", "Forest"] } [.cast "Erode", .pick ["Bear Cub"]]
    (fun r => [yard r "Bear Cub" == 1, landCount r 1 == 16, tappedLands r 1 == 1, r.count .library "Forest" (some 1) == 0]) [.yes, .pick ["Forest"]],
  p "Erode on a planeswalker, no search" { hand := ["Erode"], theirs := ["Ajani, Caller of the Pride"], theirLibrary := ["Forest"] }
    [.cast "Erode", .pick ["Ajani, Caller of the Pride"]] (fun r => [yard r "Ajani, Caller of the Pride" == 1, landCount r 1 == 15]) [.no]
    (fix := withCounters "Ajani, Caller of the Pride" .loyalty 4),
  p "Graduation Day" { field := ["Graduation Day", "Savannah Lions"], hand := ["Stab"], theirs := ["Bear Cub"] }
    [.cast "Stab", .pick ["Bear Cub"], .pick ["Savannah Lions"]] fun r => [r.pt "Savannah Lions" == some (3, 2), yard r "Bear Cub" == 1],
  p "Graduation Day and a spell without a creature" { field := ["Graduation Day", "Savannah Lions"], hand := ["Opt", "Boltwave", "Burst Lightning"] }
    [.cast "Opt", .resolve, .cast "Boltwave", .resolve, .cast "Burst Lightning", .no, .pick ["player 1"]]
    fun r => [r.pt "Savannah Lions" == some (2, 1), r.life 1 == 15],
  p "Group Project" { hand := ["Group Project"], field := ["Bear Cub", "Savannah Lions"] }
    [.cast "Group Project", .resolve, .cast "Group Project", .pick ["Bear Cub", "Savannah Lions", "Spirit"]]
    fun r => [onField r "Spirit" == 2, r.pt "Spirit" == some (2, 2), tappedLands r == 2, r.tapped "Bear Cub", r.tapped "Savannah Lions", exiled r "Group Project" == 1],
  p "Group Project without three untapped creatures" { yard := ["Group Project"], field := ["Bear Cub", "Savannah Lions"] }
    [.cast "Group Project"] fun r => [onField r "Spirit" == 0, yard r "Group Project" == 1],
  p "Harsh Annotation" { hand := ["Harsh Annotation"], theirs := ["Serra Angel"] } [.cast "Harsh Annotation", .pick ["Serra Angel"]]
    fun r => [yard r "Serra Angel" == 1, r.count .battlefield "Inkling" (some 1) == 1, r.count .battlefield "Inkling" (some 0) == 0],
  p "Honorbound Page" { hand := ["Honorbound Page"], field := ["Bear Cub"], theirs := ["Magnigoth Sentry"] }
    [.cast "Honorbound Page", .resolve, .cast "Forum's Favor", .pick ["Bear Cub"], .resolve, .attack ["Bear Cub"], .wait .endCombat]
    fun r => [r.has "Honorbound Page" .firstStrike, r.has "Bear Cub" .flying, r.life 1 == 17],
  p "Informed Inkwright" { field := ["Informed Inkwright"], hand := ["Giant Growth", "Opt"] }
    [.cast "Opt", .resolve, .cast "Giant Growth", .pick ["Informed Inkwright"], .resolve, .attack ["Informed Inkwright"], .wait .endCombat]
    fun r => [onField r "Inkling" == 1, r.has "Inkling" .flying, !r.tapped "Informed Inkwright", r.life 1 == 15],
  p "Inkshape Demonstrator" { field := ["Inkshape Demonstrator", "Bear Cub"], hand := ["Giant Growth"] }
    [.cast "Giant Growth", .pick ["Bear Cub"], .resolve, .attack ["Inkshape Demonstrator"], .wait .endCombat]
    fun r => [r.life 1 == 16, r.life 0 == 24],
  p "Inkshape Demonstrator, ward" { field := ["Inkshape Demonstrator"], theirHand := ["Unsummon"] } []
    (fun r => [onField r "Inkshape Demonstrator" == 1, yard r "Unsummon" == 1]) [.cast "Unsummon", .pick ["Inkshape Demonstrator"], .no],
  p "Interjection" { field := ["Bear Cub"], hand := ["Interjection"], theirs := ["Magnigoth Sentry"] }
    [.attack ["Bear Cub"], .wait .declareBlockers, .cast "Interjection", .pick ["Bear Cub"], .wait .main2]
    (fun r => [yard r "Magnigoth Sentry" == 1, r.pt "Bear Cub" == some (4, 4), damageOn r "Bear Cub" == [0]]) [.block [("Magnigoth Sentry", "Bear Cub")]] ]

private def white2 : List Test := [
  p "Joined Researchers" { field := ["Joined Researchers"], theirHand := ["Opt"] } ([.wait .endStep, .resolve, .wait .main1 true, .cast "Secret Rendezvous"])
    fun r => [r.has "Joined Researchers" .firstStrike, r.handSize 0 == 4, r.handSize 1 == 5, exiled r "Secret Rendezvous" == 0],
  p "Joined Researchers, no more cards than you" { field := ["Joined Researchers"], hand := ["Opt"], theirHand := ["Opt"] } [.wait .endStep, .resolve]
    fun r => [exiled r "Secret Rendezvous" == 0],
  p "Owlin Historian" { hand := ["Owlin Historian"], library := ["Dig Site Inventory", "Opt"], field := ["Bear Cub"] }
    [.cast "Owlin Historian", .pick ["Dig Site Inventory"], .resolve, .cast "Dig Site Inventory", .pick ["Bear Cub"]]
    fun r => [r.pt "Owlin Historian" == some (3, 4), r.has "Owlin Historian" .flying, r.pt "Bear Cub" == some (3, 3), onTop r 1 == ["Opt"]],
  p "Owlin Historian when two cards leave together" { field := ["Owlin Historian"], hand := ["Macabre Waltz", "Opt"], yard := ["Bear Cub", "Savannah Lions"] }
    [.cast "Macabre Waltz", .pick ["Bear Cub", "Savannah Lions"], .pick ["Opt"]] fun r => [r.pt "Owlin Historian" == some (3, 4), yard r "Opt" == 1],
  p "Practiced Offense, double strike" { field := ["Bear Cub", "Savannah Lions"], hand := ["Practiced Offense"], theirs := ["Healer's Hawk"] }
    [.cast "Practiced Offense", .pick ["player 0"], .pick ["Bear Cub"], .pick ["double strike"], .resolve, .attack ["Bear Cub"], .wait .endCombat]
    fun r => [r.life 1 == 14, r.pt "Savannah Lions" == some (3, 2), r.pt "Healer's Hawk" == some (1, 1)],
  p "Practiced Offense, lifelink, with flashback" { field := ["Bear Cub"], yard := ["Practiced Offense"], theirs := ["Swab Goblin"] }
    [.cast "Practiced Offense", .pick ["player 1"], .pick ["Bear Cub"], .pick ["lifelink"], .resolve, .attack ["Bear Cub"], .wait .endCombat]
    fun r => [r.life 1 == 18, r.life 0 == 22, r.pt "Swab Goblin" == some (3, 3), exiled r "Practiced Offense" == 1, tappedLands r == 2],
  p "Primary Research" { hand := ["Primary Research"], yard := ["Bear Cub", "Serra Angel", "Opt", "Forest"] }
    [.cast "Primary Research", .pick ["Serra Angel", "Bear Cub"], .resolve, .wait .endStep, .resolve]
    fun r => [onField r "Bear Cub" == 1, yard r "Serra Angel" == 1, yard r "Forest" == 1, r.handSize 0 == 1],
  p "Primary Research in a quiet turn" { field := ["Primary Research"], yard := ["Bear Cub"], theirYard := ["Think Twice"] } [.wait .endStep, .resolve]
    (fun r => [r.handSize 0 == 0, r.handSize 1 == 1]) [.wait .main2, .cast "Think Twice"],
  p "Quill-Blade Laureate" { hand := ["Quill-Blade Laureate"], field := ["Bear Cub"] }
    [.cast "Quill-Blade Laureate", .resolve, .cast "Twofold Intent", .pick ["Bear Cub"], .resolve, .attack ["Bear Cub"], .wait .endCombat]
    fun r => [r.has "Quill-Blade Laureate" .doubleStrike, r.life 1 == 14, r.pt "Bear Cub" == some (3, 2)],
  p "Rapier Wit in your turn" { hand := ["Rapier Wit"], theirs := ["Bear Cub"] } [.cast "Rapier Wit", .pick ["Bear Cub"], .resolve, .wait .endStep, .wait .main1]
    fun r => [r.handSize 0 == 1, r.tapped "Bear Cub", r.counters "Bear Cub" .stun == 0],
  p "Rapier Wit in their turn" { hand := ["Rapier Wit"], theirs := ["Bear Cub"] } (theirMain ++ [.cast "Rapier Wit", .pick ["Bear Cub"]])
    fun r => [r.handSize 0 == 1, r.tapped "Bear Cub", r.counters "Bear Cub" .stun == 0],
  p "Rehearsed Debater" { field := ["Rehearsed Debater"], hand := ["Stab", "Opt"], theirs := ["Bear Cub"] }
    [.cast "Opt", .resolve, .cast "Stab", .pick ["Bear Cub"]] fun r => [r.pt "Rehearsed Debater" == some (4, 4), r.has "Rehearsed Debater" .vigilance],
  p "Restoration Seminar" { hand := ["Restoration Seminar"], yard := ["Serra Angel", "Bear Cub", "Forest", "Opt"] }
    ([.cast "Restoration Seminar", .pick ["Serra Angel"]] ++ nextMain ++ [.yes, .pick ["Bear Cub"]])
    fun r => [onField r "Serra Angel" == 1, onField r "Bear Cub" == 1, exiled r "Restoration Seminar" == 1, yard r "Forest" == 1],
  p "Shattered Acolyte" { field := ["Shattered Acolyte"], theirs := ["Phyrexian Arena", "Bear Cub"] }
    [.attack ["Shattered Acolyte"], .wait .main2, .use "Shattered Acolyte", .pick ["Bear Cub", "Phyrexian Arena"]]
    fun r => [r.life 0 == 22, yard r "Phyrexian Arena" == 1, yard r "Shattered Acolyte" == 1, onField r "Bear Cub" == 1, tappedLands r == 1],
  p "Soaring Stoneglider with cards from the graveyard" { hand := ["Soaring Stoneglider"], yard := ["Opt", "Stab", "Bear Cub"] }
    [.cast "Soaring Stoneglider", .pick ["mode 0"], .pick ["Opt", "Bear Cub"]]
    fun r => [r.pt "Soaring Stoneglider" == some (4, 3), r.has "Soaring Stoneglider" .flying, r.has "Soaring Stoneglider" .vigilance, tappedLands r == 3, yard r "Stab" == 1,
      exiled r "Opt" == 1, exiled r "Bear Cub" == 1],
  p "Soaring Stoneglider for more mana" { hand := ["Soaring Stoneglider"], yard := ["Opt"] }
    [.cast "Soaring Stoneglider", .pick ["mode 1"]] fun r => [onField r "Soaring Stoneglider" == 1, tappedLands r == 5, yard r "Opt" == 1],
  p "Spiritcall Enthusiast" { field := ["Spiritcall Enthusiast", "Bear Cub"], hand := ["Dragon Fodder"] }
    [.cast "Dragon Fodder", .resolve, .cast "Scrollboost", .pick ["Bear Cub", "Goblin"]]
    fun r => [r.pt "Bear Cub" == some (4, 4), r.pt "Goblin" == some (3, 3), exiled r "Scrollboost" == 0, r.pt "Spiritcall Enthusiast" == some (3, 3)],
  p "Spiritcall Enthusiast and creatures that aren't tokens" { field := ["Spiritcall Enthusiast"], hand := ["Bear Cub"], theirHand := ["Resolute Reinforcements"] }
    [.cast "Bear Cub", .resolve, .wait .main2] (fun r => [exiled r "Scrollboost" == 0, onField r "Bear Cub" == 1, onField r "Soldier" == 1]) [.cast "Resolute Reinforcements"],
  p "Scrollboost with one target" { field := ["Spiritcall Enthusiast", "Bear Cub"], hand := ["Dragon Fodder"] }
    [.cast "Dragon Fodder", .resolve, .cast "Scrollboost", .pick ["Bear Cub"]] fun r => [r.pt "Bear Cub" == some (4, 4), r.pt "Goblin" == some (1, 1)],
  p "Stand Up for Yourself" { hand := ["Stand Up for Yourself"], theirs := ["Bear Cub", "Serra Angel"] }
    [.cast "Stand Up for Yourself", .pick ["Bear Cub", "Serra Angel"]] fun r => [yard r "Serra Angel" == 1, onField r "Bear Cub" == 1],
  p "Stirring Hopesinger" { field := ["Stirring Hopesinger", "Bear Cub"], hand := ["Stab", "Opt"], theirs := ["Savannah Lions", "Swab Goblin"] }
    [.cast "Opt", .resolve, .cast "Stab", .pick ["Savannah Lions"], .resolve, .attack ["Stirring Hopesinger"], .wait .endCombat]
    fun r => [r.pt "Stirring Hopesinger" == some (2, 4), r.pt "Bear Cub" == some (3, 3), r.pt "Swab Goblin" == some (2, 2), r.life 0 == 22, r.life 1 == 18,
      !canBlock r "Swab Goblin" "Stirring Hopesinger"],
  p "Stone Docent" { yard := ["Stone Docent"], library := ["Opt", "Stab"] } [.use "Stone Docent", .pick ["Opt"]]
    fun r => [r.life 0 == 22, yard r "Opt" == 1, exiled r "Stone Docent" == 1, tappedLands r == 1],
  p "Stone Docent only at sorcery speed" { yard := ["Stone Docent"] } [.wait .beginCombat, .use "Stone Docent"]
    fun r => [r.life 0 == 22, r.game.step == .main2],
  p "Summoned Dromedary" { yard := ["Summoned Dromedary"] } [.use "Summoned Dromedary", .resolve, .cast "Summoned Dromedary"]
    fun r => [r.pt "Summoned Dromedary" == some (4, 3), r.has "Summoned Dromedary" .vigilance, tappedLands r == 6] ]

def white : List Test := white1 ++ white2

end MTG.Test.SOS
