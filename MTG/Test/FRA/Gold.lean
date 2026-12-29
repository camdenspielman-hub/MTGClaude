import MTG.Test.LorwynRulings

/-! # Scenarios for Reality Fracture: multicolored cards -/

namespace MTG.Test.FRA
open MTG.Cards

/-- There is one Jace token, with this many loyalty counters. -/
private def jaceHas (r : Result) (n : Nat) : Bool := onField r "Jace" == 1 && r.counters "Jace" .loyalty == n
private def loyal (n : String) (k : Nat) : Game → Game := withCounters n .loyalty k
private def opts (n : Nat) : List String := List.replicate n "Opt"
private def mine (r : Result) (n : String) : Nat := r.count .battlefield n (some 0)

private def charms : List Test := [
  p "Fatehold Charm draws" { hand := ["Fatehold Charm"] } [.cast "Fatehold Charm", .pick ["mode 0"]] fun r => [r.handSize 0 == 1, jaceHas r 2],
  p "Fatehold Charm returns a creature" { hand := ["Fatehold Charm"], theirs := ["Serra Angel"] } [.cast "Fatehold Charm", .pick ["mode 1"], .pick ["Serra Angel"]]
    fun r => [inHand r "Serra Angel" 1 == 1],
  p "Fatehold Charm returns a spell" { field := ["Bear Cub"], hand := ["Fatehold Charm"], theirHand := ["Hero's Downfall"] }
    (theirMain ++ [.cast "Fatehold Charm", .pick ["mode 1"], .pick ["Hero's Downfall"]])
    (fun r => [inHand r "Hero's Downfall" 1 == 1, onField r "Bear Cub" == 1]) (theirMain ++ [.cast "Hero's Downfall", .pick ["Bear Cub"]]),
  p "Fatehold Charm helps creatures" { field := ["Bear Cub"], hand := ["Fatehold Charm"], theirs := ["Swab Goblin"] } [.cast "Fatehold Charm", .pick ["mode 2"]]
    fun r => [r.pt "Bear Cub" == some (3, 4), r.pt "Swab Goblin" == some (2, 2)],
  p "Konstrari Charm hits a flier" { hand := ["Konstrari Charm"], theirs := ["Bear Cub", "Serra Angel"] } [.cast "Konstrari Charm", .pick ["mode 0"], .pick ["Serra Angel"]]
    fun r => [yard r "Serra Angel" == 1],
  p "Konstrari Charm gives counters" { field := ["Bear Cub"], hand := ["Konstrari Charm"] } [.cast "Konstrari Charm", .pick ["mode 1"], .pick ["Bear Cub"]]
    fun r => [r.counters "Bear Cub" .p1p1 == 2, r.has "Bear Cub" .trample],
  p "Konstrari Charm makes mana" { field := ["Mountain", "Forest"], hand := ["Konstrari Charm", "Solitary Cell", "Adaptive Automaton"], noLands := true }
    [.cast "Konstrari Charm", .pick ["mode 2"], .resolve, .cast "Adaptive Automaton"] fun r => [onField r "Adaptive Automaton" == 1, tappedLands r == 2],
  p "Stingerquill Charm burns" { hand := ["Stingerquill Charm"] } [.cast "Stingerquill Charm", .pick ["mode 0"], .pick ["player 1"]] fun r => [r.life 1 == 17],
  p "Stingerquill Charm helps a creature" { field := ["Bear Cub"], hand := ["Stingerquill Charm"] } [.cast "Stingerquill Charm", .pick ["mode 1"], .pick ["Bear Cub"]]
    fun r => [r.has "Bear Cub" .firstStrike, r.has "Bear Cub" .deathtouch],
  p "Stingerquill Charm makes a Cadet" { field := ["Bear Cub"], hand := ["Stingerquill Charm"] }
    [.cast "Stingerquill Charm", .pick ["mode 2"], .resolve, .attack ["Cadet"], .wait .endCombat] fun r => [r.life 1 == 18, !r.has "Bear Cub" .haste],
  p "Theorix Charm counters" { hand := ["Theorix Charm"], theirHand := ["Opt"] } (theirMain ++ [.cast "Theorix Charm", .pick ["mode 0"], .pick ["Opt"]])
    (fun r => [yard r "Opt" == 1, r.handSize 1 == 1]) (theirMain ++ [.cast "Opt", .no]),
  p "Theorix Charm is paid for" { hand := ["Theorix Charm"], theirHand := ["Opt"] } (theirMain ++ [.cast "Theorix Charm", .pick ["mode 0"], .pick ["Opt"]])
    (fun r => [r.handSize 1 == 2, tappedLands r 1 == 3]) (theirMain ++ [.cast "Opt", .yes]),
  p "Theorix Charm shrinks" { hand := ["Theorix Charm"], theirs := ["Serra Angel"] } [.cast "Theorix Charm", .pick ["mode 1"], .pick ["Serra Angel"]]
    fun r => [r.pt "Serra Angel" == some (2, 2)],
  p "Theorix Charm mills" { hand := ["Theorix Charm"] } [.cast "Theorix Charm", .pick ["mode 2"]] fun r => [yard r "Wastes" == 3, r.handSize 0 == 1],
  p "Vigorbloom Charm protects" { field := ["Phyrexian Arena"], hand := ["Vigorbloom Charm"] } [.cast "Vigorbloom Charm", .pick ["mode 0"], .pick ["Phyrexian Arena"]]
    fun r => [r.has "Phyrexian Arena" .hexproof, r.has "Phyrexian Arena" .indestructible],
  p "Vigorbloom Charm draws" { hand := ["Vigorbloom Charm"] } [.cast "Vigorbloom Charm", .pick ["mode 1"]] fun r => [r.handSize 0 == 1, r.life 0 == 23],
  p "Vigorbloom Charm starts a fight" { field := ["Bear Cub"], hand := ["Vigorbloom Charm"], theirs := ["Swab Goblin"] }
    [.cast "Vigorbloom Charm", .pick ["mode 2"], .pick ["Bear Cub"], .pick ["Swab Goblin"]] fun r => [r.pt "Bear Cub" == some (3, 3), yard r "Swab Goblin" == 1]]

private def aToF : List Test := [
  p "Aerid Konstrari" { hand := ["Aerid Konstrari"] } [.cast "Aerid Konstrari", .resolve, .use "Aerid Konstrari"]
    fun r => [onField r "Heartwood" == 2, r.pt "Aerid Konstrari" == some (7, 4), r.has "Aerid Konstrari" .flying],
  p "Aerid Konstrari dies" { field := ["Aerid Konstrari"], hand := ["Hero's Downfall"] } [.cast "Hero's Downfall", .pick ["Aerid Konstrari"]]
    fun r => [onField r "Heartwood" == 1],
  p "Avatar of Burgeoning Echoes" { field := ["Avatar of Burgeoning Echoes"], hand := ["Forest"] } [.play "Forest"] fun r => [jaceHas r 2],
  p "Avatar of Burgeoning Echoes, −10" { field := ["Avatar of Burgeoning Echoes", "Ajani Resolute", "Bear Cub"], theirs := ["Forest"] }
    [.use "Ajani Resolute" 3, .pick ["Bear Cub"]] (fun r => [r.pt "Bear Cub" == some (17, 17), yard r "Ajani Resolute" == 1]) (fix := loyal "Ajani Resolute" 10),
  p "Blessed Ghoul" { field := ["Blessed Ghoul"] } [.attack ["Blessed Ghoul"], .wait .endCombat] fun r => [r.life 0 == 21, r.life 1 == 19],
  p "Blessed Ghoul comes back" { yard := ["Blessed Ghoul"] } [.use "Blessed Ghoul"] fun r => [inHand r "Blessed Ghoul" == 1, tappedLands r == 3],
  p "Bloombrute draws once each turn" { field := ["Bloombrute"], hand := ["Moment of Triumph", "Moment of Triumph"] }
    [.cast "Moment of Triumph", .pick ["Bloombrute"], .resolve, .cast "Moment of Triumph", .pick ["Bloombrute"]] fun r => [r.handSize 0 == 1, r.life 0 == 24],
  p "Bloombrute's ability" { field := ["Bloombrute", "Bear Cub"] } [.use "Bloombrute", .pick ["Bear Cub"]] fun r => [r.has "Bear Cub" .trample, r.has "Bear Cub" .lifelink],
  p "Charge the Sanctum, everyone" { field := ["Bear Cub", "Savannah Lions"], hand := ["Charge the Sanctum"] } [.cast "Charge the Sanctum", .pick ["mode 0"]]
    fun r => [r.pt "Bear Cub" == some (4, 2), r.pt "Savannah Lions" == some (4, 1)],
  p "Charge the Sanctum, one creature" { field := ["Bear Cub"], hand := ["Charge the Sanctum"] } [.cast "Charge the Sanctum", .pick ["mode 1"], .pick ["Bear Cub"]]
    fun r => [r.pt "Bear Cub" == some (5, 3), r.has "Bear Cub" .firstStrike, r.counters "Bear Cub" .p1p1 == 1],
  p "Clash of Elements, top" { hand := ["Clash of Elements"], theirs := ["Serra Angel"] } [.cast "Clash of Elements", .pick ["Serra Angel"]]
    (fun r => [onTop r 1 1 == ["Serra Angel"], r.life 1 == 18]) [.yes],
  p "Clash of Elements, bottom" { hand := ["Clash of Elements"], theirs := ["Serra Angel"] } [.cast "Clash of Elements", .pick ["Serra Angel"]]
    (fun r => [((r.game.player 1).library.getLast?.map fun o => (r.game.obj o).card.name) == some "Serra Angel", r.life 1 == 20]) [.no],
  p "Craftwork Crusher" { hand := ["Craftwork Crusher"], theirs := ["Serra Angel"] } [.cast "Craftwork Crusher", .pick ["mode 0", "mode 1"], .pick ["Serra Angel"]]
    fun r => [yard r "Serra Angel" == 1, onField r "Cadet" == 1, r.handSize 0 == 0, r.has "Craftwork Crusher" .trample],
  p "Craftwork Crusher draws" { hand := ["Craftwork Crusher"], theirs := ["Serra Angel"] } [.cast "Craftwork Crusher", .pick ["mode 1", "mode 2"]]
    fun r => [onField r "Serra Angel" == 1, onField r "Cadet" == 1, r.handSize 0 == 1],
  p "Denzilore Fatehold" { field := ["Bear Cub"], hand := ["Opt", "Denzilore Fatehold"], theirs := ["Swab Goblin"] }
    [.wait .beginCombat, .cast "Denzilore Fatehold", .resolve, .cast "Opt"]
    fun r => [r.pt "Denzilore Fatehold" == some (4, 5), r.pt "Bear Cub" == some (3, 3), r.pt "Swab Goblin" == some (2, 2), r.has "Denzilore Fatehold" .flying],
  p "Desperate Futurescribe" { field := ["Desperate Futurescribe", "Bear Cub"] } [.wait .beginCombat, .pick ["Bear Cub"], .wait .declareAttackers]
    fun r => [r.pt "Bear Cub" == some (3, 3), r.counters "Bear Cub" .p1p1 == 0, r.has "Desperate Futurescribe" .flying],
  p "Desperate Futurescribe after a scry" { field := ["Desperate Futurescribe", "Bear Cub"], hand := ["Opt"] }
    [.cast "Opt", .wait .beginCombat, .pick ["Bear Cub"], .wait .declareAttackers] fun r => [r.pt "Bear Cub" == some (3, 3), r.counters "Bear Cub" .p1p1 == 1],
  p "Emergency Phytomedic and Seed Suture" { field := ["Bear Cub"], hand := ["Emergency Phytomedic"] }
    [.cast "Emergency Phytomedic", .resolve, .cast "Seed Suture", .pick ["Bear Cub"]] fun r => [r.pt "Bear Cub" == some (3, 3), r.life 0 == 21, tappedLands r == 2],
  p "Entrust the Spark" { field := ["Ajani Resolute"], hand := ["Entrust the Spark"], library := ["Bear Cub", "Chandra, Torch of Defiance"] }
    [.cast "Entrust the Spark", .yes, .pick ["Ajani Resolute"], .pick ["Chandra, Torch of Defiance"]]
    (fun r => [yard r "Ajani Resolute" == 1, r.counters "Chandra, Torch of Defiance" .loyalty == 4]) (fix := loyal "Ajani Resolute" 2),
  p "Entrust the Spark, nothing sacrificed" { field := ["Ajani Resolute"], hand := ["Entrust the Spark"], library := ["Chandra, Torch of Defiance"] }
    [.cast "Entrust the Spark", .no] (fun r => [onField r "Ajani Resolute" == 1, inLibrary r "Chandra, Torch of Defiance" == 1]) (fix := loyal "Ajani Resolute" 2),
  p "Fatehold Chronologist and Peer Review" { hand := ["Fatehold Chronologist"], library := ["Opt"] }
    [.cast "Fatehold Chronologist", .resolve, .cast "Peer Review", .pick ["Opt"]]
    fun r => [onField r "Cadet" == 1, yard r "Opt" == 1, r.has "Fatehold Chronologist" .flying],
  p "Ferocity of the Hunt" { field := ["Bear Cub"], hand := ["Ferocity of the Hunt"] } [.wait .beginCombat, .cast "Ferocity of the Hunt", .pick ["Bear Cub"]]
    fun r => [r.pt "Bear Cub" == some (3, 2), r.has "Bear Cub" .deathtouch],
  p "Ferocity of the Hunt and a death" { hand := ["Ferocity of the Hunt", "Hero's Downfall"], theirs := ["Bear Cub"] }
    [.cast "Ferocity of the Hunt", .pick ["Bear Cub"], .resolve, .cast "Hero's Downfall", .pick ["Bear Cub"]]
    fun r => [r.count .battlefield "Bear Cub" (some 1) == 1, r.tapped "Bear Cub", r.pt "Bear Cub" == some (2, 2), yard r "Ferocity of the Hunt" == 1],
  p "Frostbite Pyromental" { hand := ["Frostbite Pyromental"] }
    [.cast "Frostbite Pyromental", .resolve, .attack ["Frostbite Pyromental"], .wait .endStep, .wait .upkeep]
    fun r => [r.life 1 == 16, r.handSize 0 == 2, yard r "Frostbite Pyromental" == 1]]

private def gToP : List Test := [
  p "Grim Repriser" { hand := ["No Admittance"], yard := ["Grim Repriser"] } [.cast "No Admittance", .pick ["player 1"], .resolve, .use "Grim Repriser"]
    fun r => [onField r "Grim Repriser" == 1, r.counters "Grim Repriser" .finality == 1],
  p "Grim Repriser's prowess" { field := ["Grim Repriser"], hand := ["Opt"] } [.cast "Opt"] fun r => [r.pt "Grim Repriser" == some (3, 3)],
  { p "Grim Repriser and combat damage" { field := ["Bear Cub"], yard := ["Grim Repriser"] } [.attack ["Bear Cub"], .wait .main2, .use "Grim Repriser"]
      fun r => [yard r "Grim Repriser" == 1, r.life 1 == 18] with unfinished := true },
  p "Ingris Stingerquill" { field := ["Ingris Stingerquill", "Bear Cub", "Savannah Lions"] } [.attack ["Bear Cub", "Savannah Lions"], .wait .endCombat]
    fun r => [r.life 1 == 14, r.has "Ingris Stingerquill" .flying],
  p "Ingris Stingerquill makes Cadets" { field := ["Ingris Stingerquill"], hand := ["Savannah Lions"] }
    [.cast "Savannah Lions", .resolve, .use "Ingris Stingerquill", .resolve, .attack ["Cadet", "Savannah Lions"], .wait .endCombat] fun r => [r.life 1 == 14],
  p "Konstrari Improviser and Soul Tether" { hand := ["Konstrari Improviser"] } [.cast "Konstrari Improviser", .resolve, .cast "Soul Tether"]
    fun r => [onField r "Heartwood" == 1, tappedLands r == 5],
  p "Kwia Vigorbloom" { field := ["Kwia Vigorbloom"], hand := ["Moment of Triumph"] }
    [.attack ["Kwia Vigorbloom"], .wait .main2, .cast "Moment of Triumph", .pick ["Kwia Vigorbloom"]]
    fun r => [r.life 0 == 28, onField r "Lotus" == 1, r.has "Kwia Vigorbloom" .flying, !r.tapped "Kwia Vigorbloom"],
  p "Lotus" { field := ["Kwia Vigorbloom"], hand := ["Rank Rat", "Pyre Rhymer"], noLands := true }
    [.attack ["Kwia Vigorbloom"], .wait .main2, .cast "Pyre Rhymer"] fun r => [onField r "Pyre Rhymer" == 1, onField r "Lotus" == 0],
  p "Kwia Vigorbloom, ward" { field := ["Kwia Vigorbloom"], theirHand := ["Hero's Downfall"] } []
    (fun r => [onField r "Kwia Vigorbloom" == 1, yard r "Hero's Downfall" == 1]) [.cast "Hero's Downfall", .pick ["Kwia Vigorbloom"], .no],
  p "Mind Meanderer" { hand := ["Mind Meanderer"], theirs := ["Bear Cub"] } [.cast "Mind Meanderer", .pick ["Bear Cub"]]
    fun r => [yard r "Bear Cub" == 1, damageOn r "Mind Meanderer" == [2], !r.has "Mind Meanderer" .vigilance, r.has "Mind Meanderer" .flying],
  p "Mind Meanderer with a Jace" { field := ["Mind Meanderer", "Jace, Reality Sculptor"] } [] (fun r => [r.has "Mind Meanderer" .vigilance])
    (fix := loyal "Jace, Reality Sculptor" 5),
  p "Null Summoner" { field := only ["Island"] 4 ++ only ["Swamp"] 5, hand := ["Null Summoner"], yard := opts 7, theirHand := ["Opt", "Forest", "Serra Angel"], noLands := true }
    [.cast "Null Summoner", .pick ["Serra Angel"], .resolve, .cast "Serra Angel"] fun r => [mine r "Serra Angel" == 1, r.handSize 1 == 2],
  { p "Null Summoner without threshold" { hand := ["Null Summoner"], yard := opts 6, theirHand := ["Opt", "Forest"] } [.cast "Null Summoner", .resolve, .cast "Opt"]
      fun r => [exiled r "Opt" == 1] with unfinished := true },
  p "Null Summoner wasn't cast" { hand := ["Zombify"], yard := ["Null Summoner"], theirHand := ["Opt"] } [.cast "Zombify", .pick ["Null Summoner"]]
    fun r => [onField r "Null Summoner" == 1, inHand r "Opt" 1 == 1],
  p "Paradox Shaper and Omit Variables" { field := ["Paradox Shaper"] } (nextMain ++ [.cast "Omit Variables"]) fun r => [yard r "Wastes" == 3],
  p "Paradox Shaper isn't prepared at first" { hand := ["Paradox Shaper"] } [.cast "Paradox Shaper", .resolve, .cast "Omit Variables"]
    fun r => [r.game.turn == 7, r.game.step == .main1, yard r "Wastes" == 3],
  p "Paradox Shaper hides a card" { field := ["Paradox Shaper"], yard := ["Opt", "Stab"] } [.use "Paradox Shaper", .pick ["Stab"]]
    fun r => [((r.game.player 0).library.getLast?.map fun o => (r.game.obj o).card.name) == some "Stab", yard r "Opt" == 1],
  p "Primal Witchstalker" { hand := ["Primal Witchstalker"], library := ["Opt", "Forest", "Stab", "Bear Cub"] } [.cast "Primal Witchstalker", .pick ["Forest"]]
    fun r => [landCount r == 16, tappedLands r == 4, (r.game.player 0).graveyard.length == 3, r.has "Primal Witchstalker" .menace],
  p "Proctor of Potential" { field := ["Proctor of Potential"], hand := ["Bear Cub"], library := ["Opt"] } [.cast "Bear Cub", .pick ["Opt"]]
    fun r => [yard r "Opt" == 1],
  p "Proctor of Potential returns" { hand := ["Opt"], yard := ["Proctor of Potential"] } [.cast "Opt", .resolve, .use "Proctor of Potential"]
    fun r => [r.counters "Proctor of Potential" .finality == 1, tappedLands r == 3],
  { p "Proctor of Potential stays in the graveyard" { yard := ["Proctor of Potential"] } [.use "Proctor of Potential"]
      fun r => [yard r "Proctor of Potential" == 1] with unfinished := true },
  p "Prudent Fateseer and Peer Review" { hand := ["Prudent Fateseer", "Opt"], library := ["Forest", "Forest", "Stab"] }
    [.cast "Prudent Fateseer", .resolve, .cast "Peer Review", .resolve, .cast "Opt"]
    fun r => [r.pt "Prudent Fateseer" == some (2, 4), r.pt "Cadet" == some (3, 2), inHand r "Forest" == 1]]

private def rToW : List Test := [
  p "Recursive Recruitment" { hand := ["Recursive Recruitment"], yard := opts 6 } [.cast "Recursive Recruitment"] fun r => [onField r "Cadet" == 2, r.pt "Cadet" == some (2, 2)],
  p "Recursive Recruitment from the graveyard" { yard := "Recursive Recruitment" :: opts 8 } [.cast "Recursive Recruitment"]
    fun r => [(r.named .battlefield "Cadet").map (fun o => (r.game.obj o).counter .p1p1) == [2, 2], exiled r "Recursive Recruitment" == 1],
  p "Solarium Sentry" { field := ["Solarium Sentry"], hand := ["Opt"], theirHand := ["Stab", "Hero's Downfall"], theirs := ["Bear Cub"] } [.cast "Opt"]
    (fun r => [r.life 0 == 22]) [.cast "Stab", .pick ["Bear Cub"], .cast "Hero's Downfall", .pick ["Solarium Sentry"]],
  p "Solitary Cell" { hand := ["Solitary Cell", "Disenchant"], theirs := ["Bear Cub", "Serra Angel"] } [.cast "Solitary Cell", .pick ["Bear Cub"]]
    fun r => [exiled r "Bear Cub" == 1],
  p "Solitary Cell opens" { hand := ["Solitary Cell", "Disenchant"], theirs := ["Bear Cub"] }
    [.cast "Solitary Cell", .pick ["Bear Cub"], .resolve, .cast "Disenchant", .pick ["Solitary Cell"]] fun r => [onField r "Bear Cub" == 1],
  p "Solitary Cell draws" { field := ["Solitary Cell"], hand := ["Opt", "Giada, Font of Hope"] } [.use "Solitary Cell", .pick ["Giada, Font of Hope"]]
    fun r => [yard r "Giada, Font of Hope" == 1, r.handSize 0 == 2],
  p "Stingerquill Voxmancer and Vicious Verse" { field := ["Stingerquill Voxmancer"] } (nextMain ++ [.cast "Vicious Verse", .pick ["player 1"]]) fun r => [r.life 1 == 19],
  p "Stinging Vitriol" { hand := ["Stinging Vitriol"], theirHand := ["Opt", "Forest", "Stab"] } [.cast "Stinging Vitriol", .pick ["player 1"], .pick ["Stab"]]
    fun r => [r.life 1 == 18, yard r "Stab" == 1, r.handSize 1 == 2],
  p "Tam's Resistance" { field := ["Bear Cub"], hand := ["Tam's Resistance"] } [.cast "Tam's Resistance", .pick ["Bear Cub"]]
    fun r => [r.pt "Bear Cub" == some (3, 3), r.has "Bear Cub" .vigilance, jaceHas r 4],
  p "Tam's Resistance without a target" { hand := ["Tam's Resistance"], theirs := ["Bear Cub"] } [.cast "Tam's Resistance", .pick []]
    fun r => [r.pt "Bear Cub" == some (2, 2), jaceHas r 4],
  p "Tenured Tethermage" { hand := ["Tenured Tethermage"] } [.cast "Tenured Tethermage", .yes, .pick ["Swamp"]]
    fun r => [yard r "Swamp" == 1, onField r "Heartwood" == 2, r.tapped "Heartwood"],
  p "Tenured Tethermage grows" { field := ["Tenured Tethermage", "Feldon's Cane", "Solitary Cell"] } [.use "Tenured Tethermage", .pick ["Feldon's Cane", "Solitary Cell"]]
    fun r => [r.pt "Tenured Tethermage" == some (3, 3), r.tapped "Feldon's Cane", r.tapped "Solitary Cell", !r.tapped "Tenured Tethermage"],
  p "Theorix Metamage and Omit Variables" { hand := ["Theorix Metamage"], yard := opts 4 } [.cast "Theorix Metamage", .resolve, .cast "Omit Variables"]
    fun r => [r.pt "Theorix Metamage" == some (3, 3), r.has "Theorix Metamage" .flying],
  p "Theorix Metamage with six cards" { field := ["Theorix Metamage"], yard := opts 6 } [] fun r => [r.pt "Theorix Metamage" == some (2, 3), !r.has "Theorix Metamage" .flying],
  p "Twinned Vision" { hand := ["Twinned Vision"] } [.cast "Twinned Vision"] fun r => [r.handSize 0 == 1],
  p "Twinned Vision from the graveyard" { hand := ["Opt"], yard := ["Twinned Vision"] } [.cast "Twinned Vision"]
    fun r => [r.handSize 0 == 2, yard r "Opt" == 1, exiled r "Twinned Vision" == 1, tappedLands r == 3],
  p "Twisted Fates" { field := ["Bear Cub"], hand := ["Twisted Fates"], theirs := ["Serra Angel", "Swab Goblin"] }
    [.cast "Twisted Fates", .pick ["Serra Angel"], .pick ["player 0"]] fun r => [yard r "Serra Angel" == 1, r.pt "Bear Cub" == some (3, 3), r.pt "Swab Goblin" == some (2, 2)],
  p "Uldaros Theorix" { hand := ["Uldaros Theorix"], yard := ["Opt", "Bear Cub", "Dragon Fodder", "Forest"] }
    [.cast "Uldaros Theorix", .pick ["Bear Cub"], .pick ["Opt"], .pick ["Dragon Fodder"], .pick ["Bear Cub"], .pick ["Opt"], .pick ["Dragon Fodder"]]
    fun r => [onField r "Bear Cub" == 1, r.handSize 0 == 1, onField r "Goblin" == 2, exiled r "Bear Cub" == 1, yard r "Forest" == 1, r.has "Uldaros Theorix" .flying],
  p "Uldaros Theorix, no more than six" { hand := ["Uldaros Theorix"], yard := ["Serra Angel", "Dragon Fodder", "Opt"] }
    [.cast "Uldaros Theorix", .pick ["Serra Angel"], .pick ["Opt"], .pick ["Dragon Fodder"], .pick ["Serra Angel"], .pick ["Opt"], .wait .main2]
    fun r => [onField r "Serra Angel" == 1, r.handSize 0 == 1, onField r "Goblin" == 0, exiled r "Dragon Fodder" == 1],
  p "Uldaros Theorix wasn't cast" { hand := ["Zombify"], yard := ["Uldaros Theorix", "Opt"] } [.cast "Zombify", .pick ["Uldaros Theorix"]]
    fun r => [onField r "Uldaros Theorix" == 1, yard r "Opt" == 1],
  p "Vigorbloom Vanguard and Seed Suture" { field := ["Bear Cub"], hand := ["Vigorbloom Vanguard"] }
    [.cast "Vigorbloom Vanguard", .resolve, .cast "Seed Suture", .pick ["Vigorbloom Vanguard"]]
    fun r => [r.pt "Vigorbloom Vanguard" == some (3, 3), r.has "Vigorbloom Vanguard" .vigilance, !r.has "Bear Cub" .vigilance, r.life 0 == 21],
  p "Vindictive Triumph" { hand := ["Vindictive Triumph"], theirs := ["Serra Angel"] } [.cast "Vindictive Triumph", .pick ["Serra Angel"]] fun r => [exiled r "Serra Angel" == 1],
  p "Vindictive Triumph borrows" { hand := ["Vindictive Triumph"], theirs := ["Bear Cub"] } [.cast "Vindictive Triumph", .pick ["Bear Cub"]]
    fun r => [mine r "Bear Cub" == 1, r.tapped "Bear Cub"],
  p "Vindictive Triumph takes away again" { hand := ["Vindictive Triumph"], theirs := ["Bear Cub"] }
    [.cast "Vindictive Triumph", .pick ["Bear Cub"], .resolve, .wait .endStep, .wait .upkeep] fun r => [exiled r "Bear Cub" == 1],
  p "Warrior's Blades" { field := ["Bear Cub"], hand := ["Warrior's Blades"] }
    [.cast "Warrior's Blades", .pick ["player 1"], .resolve, .use "Warrior's Blades", .pick ["Bear Cub"]]
    (fun r => [r.life 1 == 17, r.life 0 == 23, r.pt "Bear Cub" == some (6, 5), tappedLands r == 5]) (fix := withCounters "Bear Cub" .p1p1 2),
  p "Warrior's Blades and a creature without counters" { field := ["Warrior's Blades", "Bear Cub", "Savannah Lions"] } [.use "Warrior's Blades", .pick ["Savannah Lions"]]
    (fun r => [r.pt "Savannah Lions" == some (4, 2), tappedLands r == 3]) (fix := withCounters "Bear Cub" .p1p1 2),
  p "Whiplash Wordsmith and Vicious Verse" { hand := ["Whiplash Wordsmith"] }
    [.cast "Whiplash Wordsmith", .resolve, .cast "Vicious Verse", .pick ["player 1"], .resolve, .attack ["Whiplash Wordsmith"], .wait .endCombat]
    fun r => [r.life 1 == 16, r.has "Whiplash Wordsmith" .flying],
  p "Whiplash Wordsmith at first" { field := ["Whiplash Wordsmith"], hand := ["Cast Away Doubt"] } []
    fun r => [!r.has "Whiplash Wordsmith" .flying, !r.has "Whiplash Wordsmith" .haste],
  p "Woodwork Prodigy and Soul Tether" { field := ["Woodwork Prodigy"] } (nextMain ++ [.cast "Soul Tether"]) fun r => [onField r "Heartwood" == 1]]

private def legends : List Test := [
  p "Edgar, Ancient Bloodlord" { field := ["Edgar, Ancient Bloodlord", "Savannah Lions"] } [.use "Edgar, Ancient Bloodlord", .pick ["Savannah Lions"]]
    fun r => [r.life 0 == 21, r.pt "Edgar, Ancient Bloodlord" == some (3, 4), r.has "Edgar, Ancient Bloodlord" .menace],
  p "Hapatra, the Desert Fang" { hand := ["Hapatra, the Desert Fang"], yard := ["Serra Angel", "Opt"], theirs := ["Quilled Greatwurm"] }
    [.cast "Hapatra, the Desert Fang", .pick ["Quilled Greatwurm"]] fun r => [r.counters "Quilled Greatwurm" .m1m1 == 5, r.pt "Quilled Greatwurm" == some (2, 2)],
  p "Karn, Gilded Guardian" { field := ["Wrecking Gecko", "Solitary Cell", "Feldon's Cane"], hand := ["Karn, Gilded Guardian"] } [.cast "Karn, Gilded Guardian"]
    fun r => [r.handSize 0 == 3, tappedLands r == 5, r.has "Karn, Gilded Guardian" .vigilance, r.has "Karn, Gilded Guardian" .trample],
  p "Kiora of Salt and Sand" { field := ["Kiora of Salt and Sand", "Ajani Resolute", "Bear Cub"], theirs := ["Swab Goblin"] }
    [.use "Ajani Resolute" 0, .resolve, .attack ["Bear Cub"], .pick ["Bear Cub"], .wait .endCombat]
    (fun r => [!r.tapped "Bear Cub", !canBlock r "Swab Goblin" "Bear Cub", r.life 1 == 18]) (fix := loyal "Ajani Resolute" 2),
  p "Kiora of Salt and Sand without a loyalty ability" { field := ["Kiora of Salt and Sand", "Ajani Resolute", "Bear Cub"], theirs := ["Swab Goblin"] }
    [.attack ["Bear Cub"], .wait .endCombat] (fun r => [r.tapped "Bear Cub", canBlock r "Swab Goblin" "Bear Cub"]) (fix := loyal "Ajani Resolute" 2),
  p "Kiora of Salt and Sand, −8" { field := ["Kiora of Salt and Sand", "Ajani Resolute"] } [.use "Ajani Resolute" 2]
    (fun r => [r.pt "Leviathan" == some (8, 8), r.has "Leviathan" .hexproof, r.counters "Ajani Resolute" .loyalty == 1]) (fix := loyal "Ajani Resolute" 9),
  p "Mabel, Valley Hero" { field := ["Savannah Lions"], hand := ["Mabel, Valley Hero", "Bear Cub"] }
    [.cast "Mabel, Valley Hero", .pick ["Mabel, Valley Hero"], .resolve, .cast "Bear Cub", .pick ["Bear Cub"]]
    fun r => [r.pt "Mabel, Valley Hero" == some (2, 3), r.pt "Bear Cub" == some (3, 3)],
  p "Saheeli, Jewel of Avishkar" { field := ["Saheeli, Jewel of Avishkar"], hand := ["Opt", "Bear Cub"] } [.cast "Opt", .resolve, .cast "Bear Cub"]
    fun r => [onField r "Thopter" == 1, r.has "Thopter" .haste, r.has "Thopter" .flying, !r.has "Bear Cub" .haste],
  p "Tam, the Possibility" { field := ["Tam, the Possibility"], hand := ["Ajani Resolute", "Bear Cub"] } [.cast "Ajani Resolute", .resolve, .cast "Bear Cub"]
    fun r => [tappedLands r == 3],
  p "Tam, the Possibility proliferates" { field := ["Tam, the Possibility", "Bear Cub", "Ajani Resolute", "Ajani, Caller of the Pride", "Chandra, Torch of Defiance"] }
    [.use "Tam, the Possibility", .pick ["Bear Cub", "Ajani Resolute"], .pick ["Bear Cub"]]
    (fun r => [r.pt "Bear Cub" == some (5, 5), r.counters "Ajani Resolute" .loyalty == 3, r.counters "Chandra, Torch of Defiance" .loyalty == 4])
    (fix := withCounters "Bear Cub" .p1p1 1 ∘ loyal "Ajani Resolute" 2 ∘ loyal "Ajani, Caller of the Pride" 4 ∘ loyal "Chandra, Torch of Defiance" 4),
  p "Vraska, Soul of Stone" { field := ["Vraska, Soul of Stone"], hand := ["Opt"] } [.cast "Opt"]
    fun r => [r.pt "Sculpture Treasure" == some (1, 1), r.has "Sculpture Treasure" .vigilance, !r.has "Vraska, Soul of Stone" .vigilance],
  p "Vraska, the Cutting Glare" { hand := ["Vraska, the Cutting Glare"], theirs := ["Serra Angel"] } [.cast "Vraska, the Cutting Glare", .pick ["Serra Angel"]]
    fun r => [yard r "Serra Angel" == 1, r.count .battlefield "Treasure" (some 1) == 1, r.has "Vraska, the Cutting Glare" .deathtouch],
  p "Vraska, the Cutting Glare with five lands" { field := only ["Swamp"] 3 ++ ["Forest", "Forest"], hand := ["Vraska, the Cutting Glare"], theirs := ["Serra Angel"], noLands := true }
    [.cast "Vraska, the Cutting Glare"] fun r => [onField r "Serra Angel" == 1, onField r "Vraska, the Cutting Glare" == 1]]

/-- What the official rulings say about these cards. -/
private def rulings : List Test := [
  -- the only target is gone, so the other mode does nothing either
  p "Ruling: Craftwork Crusher without its target" { hand := ["Craftwork Crusher"], theirs := ["Serra Angel"], theirHand := ["Unsummon"] }
    [.cast "Craftwork Crusher", .pick ["mode 0", "mode 1"], .pick ["Serra Angel"]] (fun r => [onField r "Craftwork Crusher" == 1, onField r "Cadet" == 0])
    [.once "Craftwork Crusher", .cast "Unsummon", .pick ["Serra Angel"]],
  p "Ruling: Desperate Futurescribe after a scry and a surveil" { field := ["Desperate Futurescribe", "Proctor of Potential", "Bear Cub"], hand := ["Opt", "Savannah Lions"] }
    [.cast "Opt", .resolve, .cast "Savannah Lions", .wait .beginCombat, .pick ["Bear Cub"], .wait .declareAttackers] fun r => [r.counters "Bear Cub" .p1p1 == 1],
  p "Ruling: Grim Repriser may die after the damage" { field := ["Grim Repriser"], hand := ["No Admittance", "Hero's Downfall"] }
    [.cast "No Admittance", .pick ["player 1"], .resolve, .cast "Hero's Downfall", .pick ["Grim Repriser"], .resolve, .use "Grim Repriser"]
    fun r => [r.counters "Grim Repriser" .finality == 1, r.pt "Grim Repriser" == some (2, 2)],
  -- 5 for the angel and 1 for the enchantment with X = 0
  p "Ruling: Uldaros Theorix takes X as 0" { hand := ["Uldaros Theorix"], yard := ["Serra Angel", "Ajani's Anguish"] }
    [.cast "Uldaros Theorix", .pick ["Serra Angel"], .pick ["Ajani's Anguish"], .pick ["Serra Angel"], .pick ["Ajani's Anguish"], .pick ["player 1"]]
    fun r => [onField r "Serra Angel" == 1, onField r "Ajani's Anguish" == 1, r.life 1 == 20],
  -- its mana value is 1, and it returns without counters, so it dies as a 1/0
  p "Ruling: Vindictive Triumph takes X as 0" { hand := ["Vindictive Triumph"], theirs := ["Guiding Hydra"] } [.cast "Vindictive Triumph", .pick ["Guiding Hydra"]]
    (fun r => [(r.game.player 1).graveyard.length == 1, exiled r "Guiding Hydra" == 0]) (fix := withCounters "Guiding Hydra" .p1p1 5),
  p "Ruling: Tam, the Possibility proliferates for the other player" { field := ["Tam, the Possibility", "Ajani Resolute"], theirs := ["Bear Cub"] }
    [.use "Tam, the Possibility", .pick ["Bear Cub"]] (fun r => [yard r "Bear Cub" == 1, r.counters "Ajani Resolute" .loyalty == 2])
    (fix := withCounters "Bear Cub" .m1m1 1 ∘ loyal "Ajani Resolute" 2),
  -- six lands when it triggers, five when it resolves
  p "Ruling: Vraska, the Cutting Glare counts lands twice" { field := only ["Swamp"] 3 ++ only ["Forest"] 3 ++ ["Marwyn, the Clearcutter"], hand := ["Vraska, the Cutting Glare"], theirs := ["Serra Angel"], noLands := true }
    [.cast "Vraska, the Cutting Glare", .pick ["Serra Angel"], .use "Marwyn, the Clearcutter", .pick ["Forest"]]
    fun r => [onField r "Serra Angel" == 1, landCount r == 5, onField r "Treasure" == 0],
  -- a prepare spell exists only as a copy of a prepared creature's
  { p "Ruling: a prepare spell can't be cast from hand" { hand := ["Konstrari Improviser"] } [.cast "Soul Tether"] fun r => [inHand r "Konstrari Improviser" == 1] with unfinished := true },
  -- the spell was cast, so the creature isn't prepared any more
  p "Ruling: Seed Suture without its target" { field := ["Bear Cub"], hand := ["Emergency Phytomedic"], theirHand := ["Unsummon"] }
    [.cast "Emergency Phytomedic", .resolve, .cast "Seed Suture", .pick ["Bear Cub"]] (fun r => [r.life 0 == 20, r.game.exile.isEmpty, inHand r "Bear Cub" == 1])
    [.once "Emergency Phytomedic", .cast "Unsummon", .pick ["Bear Cub"]]]

def gold : List Test := charms ++ aToF ++ gToP ++ rToW ++ legends ++ rulings

end MTG.Test.FRA
