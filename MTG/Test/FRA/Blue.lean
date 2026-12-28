import MTG.Test.LorwynRulings

/-! # Scenarios for Reality Fracture: blue cards -/

namespace MTG.Test.FRA
open MTG.Cards

/-- There is one Jace token, with this many loyalty counters. -/
private def jaceHas (r : Result) (n : Nat) : Bool := onField r "Jace" == 1 && r.counters "Jace" .loyalty == n
private def loyal (n : String) (k : Nat) : Game → Game := withCounters n .loyalty k
/-- Leave only this many cards in both libraries. -/
private def smallLibraries (n : Nat) (g : Game) : Game :=
  { g with players := g.players.map fun p => { p with library := p.library.take n } }

private def common : List Test := [
  p "Countersculpt" { hand := ["Countersculpt"], theirHand := ["Opt"] } [.cast "Countersculpt", .pick ["mode 1"], .pick ["Opt"]]
    (fun r => [yard r "Opt" == 1, r.handSize 1 == 0, jaceHas r 1, tappedLands r == 3]) [.cast "Opt"],
  p "Countersculpt with a Jace" { field := ["The Theorist, Jace Beleren"], hand := ["Countersculpt"], theirHand := ["Opt"] }
    [.cast "Countersculpt", .pick ["mode 0"], .pick ["Opt"], .pick ["The Theorist, Jace Beleren"]]
    (fun r => [yard r "Opt" == 1, r.handSize 1 == 0, jaceHas r 1, tappedLands r == 2]) [.cast "Opt"] (loyal "The Theorist, Jace Beleren" 3),
  p "Cruel Calculations" { hand := ["Dark Matter Manipulator", "Cruel Calculations"], yard := ["Opt"] }
    [.cast "Dark Matter Manipulator", .resolve, .cast "Cruel Calculations", .pick ["player 0"]] fun r => [r.handSize 0 == 3],
  p "Cruel Calculations, the other player" { hand := ["Dark Matter Manipulator", "Cruel Calculations"], theirYard := ["Opt"] }
    [.cast "Dark Matter Manipulator", .resolve, .cast "Cruel Calculations", .pick ["player 1"]] fun r => [r.handSize 0 == 0],
  p "Cryotheory Adept" { field := ["Cryotheory Adept"], hand := ["Opt"] } [.cast "Opt"] fun r => [r.pt "Cryotheory Adept" == some (3, 2)],
  p "Cryotheory Adept in the graveyard" { yard := ["Cryotheory Adept"], theirs := ["Serra Angel"] } [.use "Cryotheory Adept", .pick ["Serra Angel"]]
    fun r => [r.tapped "Serra Angel", r.counters "Serra Angel" .stun == 1, exiled r "Cryotheory Adept" == 1],
  p "Diviner of Victory and Unwind History" { hand := ["Diviner of Victory"], library := ["Opt"], theirs := ["Bear Cub", "Serra Angel"] }
    [.cast "Diviner of Victory", .resolve, .cast "Unwind History", .pick ["Bear Cub"], .pick ["Opt"]]
    fun r => [inHand r "Bear Cub" 1 == 1, yard r "Opt" == 1, r.pt "Diviner of Victory" == some (2, 2)],
  { p "Unwind History, too expensive" { hand := ["Diviner of Victory"], theirs := ["Serra Angel"] }
      [.cast "Diviner of Victory", .resolve, .cast "Unwind History"] fun r => [onField r "Serra Angel" == 1] with unfinished := true },
  p "Divining Duelist taps" { hand := ["Divining Duelist"], theirs := ["Serra Angel"] } [.cast "Divining Duelist", .pick ["mode 0"], .pick ["Serra Angel"]]
    fun r => [r.tapped "Serra Angel"],
  p "Divining Duelist untaps" { field := ["Bear Cub"], hand := ["Divining Duelist"] } [.cast "Divining Duelist", .pick ["mode 1"], .pick ["Bear Cub"]]
    (fun r => [!r.tapped "Bear Cub"]) (fix := tappedAtFirst "Bear Cub"),
  p "Divining Duelist draws" { hand := ["Divining Duelist", "Stab"], library := ["Opt"] } [.cast "Divining Duelist", .pick ["mode 2"], .pick ["Stab"]]
    fun r => [inHand r "Opt" == 1, yard r "Stab" == 1],
  p "Icy Reception counters" { hand := ["Icy Reception"], theirHand := ["Spectral Sailor"] }
    [.cast "Icy Reception", .pick ["mode 0"], .pick ["Spectral Sailor"]] (fun r => [yard r "Spectral Sailor" == 1]) [.cast "Spectral Sailor", .no],
  p "Icy Reception is paid for" { hand := ["Icy Reception"], theirHand := ["Spectral Sailor"] }
    [.cast "Icy Reception", .pick ["mode 0"], .pick ["Spectral Sailor"]]
    (fun r => [onField r "Spectral Sailor" == 1, tappedLands r 1 == 4]) [.cast "Spectral Sailor", .yes],
  { p "Icy Reception and an ordinary spell" { hand := ["Icy Reception"], theirHand := ["Opt"] }
      [.cast "Icy Reception"] (fun r => [yard r "Opt" == 1, inHand r "Icy Reception" == 1]) [.cast "Opt"] with unfinished := true },
  p "Icy Reception weakens" { hand := ["Icy Reception"], theirs := ["Serra Angel"] } [.cast "Icy Reception", .pick ["mode 1"], .pick ["Serra Angel"]]
    fun r => [r.pt "Serra Angel" == some (-1, 4)],
  p "Infinite Coursework" { hand := ["Infinite Coursework"], theirs := ["Serra Angel"] }
    [.cast "Infinite Coursework", .pick ["Serra Angel"], .wait .endStep, .wait .draw]
    fun r => [r.tapped "Serra Angel", !r.has "Serra Angel" .flying, r.pt "Serra Angel" == some (4, 4)],
  { p "Infinite Coursework unprepares" { hand := ["Diviner of Victory", "Infinite Coursework"], theirs := ["Bear Cub"] }
      [.cast "Diviner of Victory", .resolve, .cast "Infinite Coursework", .pick ["Diviner of Victory"], .resolve, .cast "Unwind History"]
      fun r => [onField r "Bear Cub" == 1, exiled r "Diviner of Victory" == 0] with unfinished := true },
  p "Jace's Machinations" { hand := ["Jace's Machinations"] } (theirMain ++ [.cast "Jace's Machinations", .resolve, .use "Jace" 1])
    fun r => [jaceHas r 5, r.handSize 0 == 1, r.game.turn == 6],
  p "Mindseeker Oculus" { hand := ["Mindseeker Oculus"] } [.cast "Mindseeker Oculus"] fun r => [jaceHas r 4],
  p "Perfected Theory, small" { hand := ["Perfected Theory"], theirs := ["Serra Angel"] } [.cast "Perfected Theory", .pick ["mode 0"], .pick ["Serra Angel"]]
    fun r => [r.pt "Serra Angel" == some (1, 1), r.has "Serra Angel" .flying],
  p "Perfected Theory, large" { field := ["Bear Cub"], hand := ["Perfected Theory"] } [.cast "Perfected Theory", .pick ["mode 1"], .pick ["Bear Cub"]]
    (fun r => [r.pt "Bear Cub" == some (5, 6)]) (fix := withCounters "Bear Cub" .p1p1 1),
  p "Plan for All Outcomes" { hand := ["Plan for All Outcomes", "Opt"], theirs := ["Serra Angel"] }
    [.cast "Plan for All Outcomes", .pick ["Serra Angel"], .resolve, .cast "Opt"]
    (fun r => [onTop r 1 1 == ["Serra Angel"], onField r "Jace" == 0]) [.pick ["top"]],
  p "Plan for All Outcomes, the first spell each turn" { field := ["Plan for All Outcomes"], hand := ["Bear Cub", "Opt", "Opt"] }
    [.cast "Bear Cub", .resolve, .cast "Opt", .resolve, .cast "Opt"] fun r => [jaceHas r 1],
  p "Precise Redaction" { hand := ["Precise Redaction"], theirs := ["Serra Angel"], theirHand := ["Stab"], field := ["Bear Cub"] }
    [.cast "Precise Redaction", .pick ["Stab"]] (fun r => [yard r "Stab" == 1, r.pt "Bear Cub" == some (2, 2)]) [.cast "Stab", .pick ["Bear Cub"]],
  { p "Precise Redaction and a blue spell" { hand := ["Precise Redaction"], theirHand := ["Opt"] } [.cast "Precise Redaction"]
      (fun r => [yard r "Opt" == 1, inHand r "Precise Redaction" == 1]) [.cast "Opt"] with unfinished := true },
  p "Protege's Awakening" { hand := ["Protege's Awakening"] } [.cast "Protege's Awakening"] fun r => [jaceHas r 6, r.handSize 0 == 1],
  p "Seasoned Cryomancer" { hand := ["Seasoned Cryomancer"], library := ["Opt", "Forest"], theirs := ["Serra Angel", "Bear Cub"] }
    [.cast "Seasoned Cryomancer", .pick ["Serra Angel"]]
    fun r => [r.tapped "Serra Angel", r.counters "Serra Angel" .stun == 1, !r.tapped "Bear Cub", yard r "Opt" == 1, yard r "Forest" == 1],
  p "Seasoned Cryomancer discards lands" { hand := ["Seasoned Cryomancer"], library := ["Forest", "Forest"], theirs := ["Serra Angel"] }
    [.cast "Seasoned Cryomancer"] fun r => [!r.tapped "Serra Angel", yard r "Forest" == 2],
  p "Seasoned Cryomancer in the graveyard" { field := ["Island"], yard := ["Seasoned Cryomancer"] } [.use "Seasoned Cryomancer"]
    fun r => [r.handSize 0 == 2, exiled r "Seasoned Cryomancer" == 1]]

private def uncommon : List Test := [
  p "Semester Foreseer and Peer Review" { hand := ["Semester Foreseer"], library := ["Opt", "Stab"] }
    [.cast "Semester Foreseer", .pick ["Opt"], .resolve, .cast "Peer Review", .pick ["Stab"]]
    fun r => [yard r "Opt" == 1, yard r "Stab" == 1, r.pt "Cadet" == some (2, 2), tappedLands r == 7],
  p "Sphinx of False Conclusions" { field := ["Sphinx of False Conclusions"], library := ["Opt"] }
    [.attack ["Sphinx of False Conclusions"], .wait .endCombat] fun r => [r.life 1 == 16, yard r "Opt" == 1, r.handSize 0 == 0],
  p "Sphinx of False Conclusions dies" { field := ["Sphinx of False Conclusions"], hand := ["Hero's Downfall"] }
    [.cast "Hero's Downfall", .pick ["Sphinx of False Conclusions"]]
    fun r => [r.pt "Sphinx of False Conclusions" == some (4, 2), yard r "Sphinx of False Conclusions" == 1],
  p "Sphinx of False Conclusions dies twice" { field := ["Sphinx of False Conclusions"], hand := ["Hero's Downfall", "Stab"] }
    [.cast "Hero's Downfall", .pick ["Sphinx of False Conclusions"], .resolve, .cast "Stab", .pick ["Sphinx of False Conclusions"]]
    fun r => [onField r "Sphinx of False Conclusions" == 0, yard r "Sphinx of False Conclusions" == 1],
  p "Sphinx's Approach" { hand := ["Sphinx's Approach"], yard := List.replicate 4 "Sphinx's Approach", library := ["Opt", "Opt", "Sphinx of False Conclusions"] }
    [.cast "Sphinx's Approach", .yes, .pick ["Sphinx of False Conclusions"]]
    fun r => [r.handSize 0 == 2, exiled r "Sphinx's Approach" == 5, onField r "Sphinx of False Conclusions" == 1],
  p "Sphinx's Approach with three others" { hand := ["Sphinx's Approach"], yard := List.replicate 3 "Sphinx's Approach", library := ["Opt", "Opt", "Sphinx of False Conclusions"] }
    [.cast "Sphinx's Approach", .yes]
    fun r => [r.handSize 0 == 2, yard r "Sphinx's Approach" == 4, onField r "Sphinx of False Conclusions" == 0],
  p "Surveillance Phantasm" { field := ["Surveillance Phantasm"] } [.use "Surveillance Phantasm", .resolve, .attack ["Surveillance Phantasm"], .wait .endCombat]
    fun r => [r.life 1 == 18, !r.tapped "Surveillance Phantasm", r.has "Surveillance Phantasm" .defender, r.has "Surveillance Phantasm" .flying],
  p "Surveillance Phantasm stays home" { field := ["Surveillance Phantasm", "Bear Cub"] } [.attack ["Surveillance Phantasm"], .wait .endCombat]
    fun r => [r.life 1 == 20],
  p "The Theorist, Jace Beleren, +1" { field := ["The Theorist, Jace Beleren"] } [.use "The Theorist, Jace Beleren" 0, .resolve, .wait .upkeep, .wait .main1]
    (fun r => [r.pt "Illusion" == some (1, 1), r.counters "The Theorist, Jace Beleren" .loyalty == 4, r.handSize 0 == 1])
    (fix := loyal "The Theorist, Jace Beleren" 3),
  p "The Theorist, Jace Beleren, −2" { field := ["The Theorist, Jace Beleren"], theirs := ["Serra Angel"] }
    [.use "The Theorist, Jace Beleren" 1, .pick ["Serra Angel"]] (fun r => [inHand r "Serra Angel" 1 == 1]) (fix := loyal "The Theorist, Jace Beleren" 3),
  p "The Theorist, Jace Beleren, −6" { field := ["The Theorist, Jace Beleren", "Bear Cub"], hand := ["Opt"], theirs := ["Serra Angel"] }
    [.use "The Theorist, Jace Beleren" 2]
    (fun r => [r.handSize 0 == 4, r.pt "Bear Cub" == some (6, 6), r.pt "Serra Angel" == some (4, 4)]) (fix := loyal "The Theorist, Jace Beleren" 6),
  p "Theorist's Proxy" { hand := ["Theorist's Proxy"] } [.cast "Theorist's Proxy"] fun r => [jaceHas r 3],
  p "Theorist's Proxy sacrificed" { field := ["Theorist's Proxy"], hand := ["Bear Cub", "Savannah Lions"], theirHand := ["Essence Scatter", "Essence Scatter"] }
    [.use "Theorist's Proxy", .resolve, .cast "Bear Cub", .resolve, .cast "Savannah Lions"]
    (fun r => [onField r "Bear Cub" == 1, yard r "Savannah Lions" == 1, yard r "Theorist's Proxy" == 1])
    [.cast "Essence Scatter", .pick ["Bear Cub"], .once "Bear Cub", .cast "Essence Scatter", .pick ["Savannah Lions"]],
  p "Undulating Witness" { field := ["Undulating Witness"] } [.use "Undulating Witness", .resolve, .use "Undulating Witness"]
    fun r => [r.pt "Undulating Witness" == some (5, 3), r.has "Undulating Witness" .flying],
  p "Undulating Witness, cycled" { hand := ["Undulating Witness"], library := ["Opt", "Swamp"] } [.use "Undulating Witness", .pick ["Swamp"]]
    fun r => [inHand r "Swamp" == 1, yard r "Undulating Witness" == 1, tappedLands r == 2],
  p "Unsummon again" { hand := ["Unsummon"], theirs := ["Serra Angel"] } [.cast "Unsummon", .pick ["Serra Angel"]] fun r => [inHand r "Serra Angel" 1 == 1],
  p "Variable Chaser and Arc of Fortune" { hand := ["Variable Chaser", "Opt", "Stab"], theirHand := ["Giant Growth"] }
    [.cast "Variable Chaser", .resolve, .cast "Arc of Fortune", .yes]
    (fun r => [r.handSize 0 == 7, yard r "Opt" == 1, yard r "Stab" == 1, inHand r "Giant Growth" 1 == 1, r.handSize 1 == 1, r.pt "Variable Chaser" == some (3, 4)])
    [.no],
  p "Arc of Fortune for the other player" { hand := ["Variable Chaser", "Opt"], theirHand := ["Giant Growth"] }
    [.cast "Variable Chaser", .resolve, .cast "Arc of Fortune", .no] (fun r => [r.handSize 0 == 1, r.handSize 1 == 7, yard r "Giant Growth" == 1]) [.yes]]

private def legends : List Test := [
  p "Arni, Humble Scribe" { field := ["Arni, Humble Scribe"], hand := ["Bear Cub"], library := ["Opt"] }
    [.use "Arni, Humble Scribe", .pick ["Opt"], .resolve, .cast "Bear Cub"] fun r => [!r.tapped "Arni, Humble Scribe", yard r "Opt" == 1],
  p "Arni, Humble Scribe and tokens" { field := ["Arni, Humble Scribe"], hand := ["Dragon Fodder"], library := ["Opt"] }
    [.use "Arni, Humble Scribe", .pick ["Opt"], .resolve, .cast "Dragon Fodder"] fun r => [r.tapped "Arni, Humble Scribe", onField r "Goblin" == 2],
  p "Chandra, Chill of Compliance finds a spell" { field := ["Chandra, Chill of Compliance"], library := ["Opt"] }
    [.use "Chandra, Chill of Compliance" 0, .pick ["Opt"]]
    (fun r => [inHand r "Opt" == 1, r.counters "Chandra, Chill of Compliance" .loyalty == 4]) (fix := loyal "Chandra, Chill of Compliance" 3),
  p "Chandra, Chill of Compliance finds a creature" { field := ["Chandra, Chill of Compliance"], library := ["Bear Cub"] }
    [.use "Chandra, Chill of Compliance" 0, .pick ["Bear Cub"]] (fun r => [yard r "Bear Cub" == 1]) (fix := loyal "Chandra, Chill of Compliance" 3),
  p "Chandra, Chill of Compliance makes mana" { field := ["Chandra, Chill of Compliance"], hand := ["Opt"], noLands := true }
    [.use "Chandra, Chill of Compliance" 1, .resolve, .cast "Opt"]
    (fun r => [yard r "Opt" == 1, r.handSize 0 == 1]) (fix := loyal "Chandra, Chill of Compliance" 3),
  p "Chandra, Chill of Compliance, mana for no creature" { field := ["Chandra, Chill of Compliance"], hand := ["Spectral Sailor"], noLands := true }
    [.use "Chandra, Chill of Compliance" 1, .resolve, .cast "Spectral Sailor", .wait .main2]
    (fun r => [inHand r "Spectral Sailor" == 1]) (fix := loyal "Chandra, Chill of Compliance" 3),
  p "Chandra, Chill of Compliance, −X" { field := ["Chandra, Chill of Compliance"], theirs := ["Serra Angel"] }
    [.use "Chandra, Chill of Compliance" 2, .num 2, .pick ["Serra Angel"]]
    (fun r => [r.tapped "Serra Angel", r.counters "Serra Angel" .stun == 2, r.counters "Chandra, Chill of Compliance" .loyalty == 1])
    (fix := loyal "Chandra, Chill of Compliance" 3),
  p "Chandra, Chill of Compliance, −6" { field := ["Chandra, Chill of Compliance"], hand := ["Bear Cub"] }
    [.use "Chandra, Chill of Compliance" 2, .resolve, .cast "Bear Cub"] (fun r => [r.handSize 0 == 1]) (fix := loyal "Chandra, Chill of Compliance" 6),
  p "Fblthp, Impossibly Lost" { field := ["Fblthp, Impossibly Lost", "Bear Cub"] } [.attack ["Bear Cub"], .wait .endCombat]
    fun r => [r.handSize 0 == 2, inLibrary r "Fblthp, Impossibly Lost" == 1, r.game.outcome.isNone],
  p "Fblthp, Impossibly Lost with an empty library" { field := ["Fblthp, Impossibly Lost", "Bear Cub"] } [.attack ["Bear Cub"], .wait .combatDamage]
    (fun r => [r.won 0]) (fix := smallLibraries 2),
  p "Geist of Saint Thalia" { field := ["Geist of Saint Thalia"], hand := ["Quick Study", "Opt"] } [.cast "Quick Study", .resolve, .cast "Opt"]
    fun r => [tappedLands r == 3, r.has "Geist of Saint Thalia" .flying],
  p "Geist of Saint Thalia and a creature spell" { field := ["Geist of Saint Thalia"], hand := ["Bear Cub"] } [.cast "Bear Cub"] fun r => [tappedLands r == 2],
  p "Hapatra, the Desert Frost" { field := ["Bear Cub"], hand := ["Hapatra, the Desert Frost"], theirs := ["Serra Angel"] }
    [.cast "Hapatra, the Desert Frost", .pick ["Serra Angel"], .resolve, .use "Hapatra, the Desert Frost", .pick ["Bear Cub"]]
    (fun r => [r.tapped "Serra Angel", r.counters "Serra Angel" .stun == 1, !r.tapped "Bear Cub"]) (fix := tappedAtFirst "Bear Cub"),
  p "Jace, Reality Sculptor, +1" { field := ["Jace, Reality Sculptor", "Island"] } [.use "Jace, Reality Sculptor" 0]
    (fun r => [jaceHas r 4, r.counters "Jace, Reality Sculptor" .loyalty == 6]) (fix := loyal "Jace, Reality Sculptor" 5),
  p "Jace, Reality Sculptor, −3" { field := ["Jace, Reality Sculptor"], theirs := ["Serra Angel", "Bear Cub"] }
    [.use "Jace, Reality Sculptor" 1, .resolve, .wait .upkeep, .wait .endCombat]
    (fun r => [r.life 0 == 20, r.counters "Jace, Reality Sculptor" .loyalty == 2, r.pt "Serra Angel" == some (-1, 4), r.pt "Bear Cub" == some (-3, 2)])
    [.attack ["Serra Angel attacks Jace, Reality Sculptor", "Bear Cub"]] (loyal "Jace, Reality Sculptor" 5),
  p "Jace, Reality Sculptor, −3, is over" { field := ["Jace, Reality Sculptor"], theirs := ["Bear Cub"] }
    [.use "Jace, Reality Sculptor" 1, .resolve, .wait .upkeep, .wait .main1 true, .wait .upkeep, .wait .endCombat]
    (fun r => [r.life 0 == 18, r.game.turn == 8]) [.wait .main2, .wait .main1 true, .wait .main2, .attack ["Bear Cub"]] (loyal "Jace, Reality Sculptor" 5),
  p "Jace, Reality Sculptor, 0" { field := ["Jace, Reality Sculptor"] } [.use "Jace, Reality Sculptor" 2]
    (fun r => [(r.game.player 1).library.length == 1, (r.game.player 0).library.length == 20, exiled r "Wastes" == 19]) (fix := loyal "Jace, Reality Sculptor" 25),
  { p "Jace, Reality Sculptor, 0, too early" { field := ["Jace, Reality Sculptor"] } [.use "Jace, Reality Sculptor" 2]
      (fun r => [exiled r "Wastes" == 0]) (fix := loyal "Jace, Reality Sculptor" 24) with unfinished := true },
  p "Lyra, Tolarian Archangel" { field := ["Lyra, Tolarian Archangel"], hand := ["Quick Study", "Opt"] }
    [.cast "Quick Study", .resolve, .cast "Opt", .resolve, .wait .endStep, .wait .upkeep]
    fun r => [r.pt "Angel" == some (3, 3), onField r "Angel" == 1, r.has "Angel" .flying],
  p "Lyra, Tolarian Archangel, two cards" { field := ["Lyra, Tolarian Archangel"], hand := ["Quick Study"] }
    [.cast "Quick Study", .resolve, .wait .endStep, .wait .upkeep] fun r => [onField r "Angel" == 0],
  p "Lyra, Tolarian Archangel hits" { field := ["Lyra, Tolarian Archangel"] }
    [.use "Lyra, Tolarian Archangel", .resolve, .attack ["Lyra, Tolarian Archangel"], .wait .endCombat] fun r => [r.life 1 == 17, r.handSize 0 == 2],
  p "Proft, Consulting Detective" { field := ["Proft, Consulting Detective"], hand := ["Opt"] } [.cast "Opt", .yes]
    fun r => [r.pt "Proft, Consulting Detective" == some (3, 3), r.handSize 0 == 2, tappedLands r == 3],
  p "Proft, Consulting Detective saves mana" { field := ["Proft, Consulting Detective"], hand := ["Opt"] } [.cast "Opt", .no]
    fun r => [r.pt "Proft, Consulting Detective" == some (2, 2), r.handSize 0 == 1, tappedLands r == 1],
  p "Ruric Thar, Biomagus" { field := ["Ruric Thar, Biomagus"], hand := ["Opt"] } [.cast "Opt"]
    fun r => [r.pt "Ruric Thar, Biomagus" == some (6, 8), r.has "Ruric Thar, Biomagus" .flying],
  p "Ruric Thar, Biomagus is a target" { field := ["Ruric Thar, Biomagus"], theirHand := ["Stab"] } []
    (fun r => [r.handSize 0 == 1, r.pt "Ruric Thar, Biomagus" == some (2, 4)]) [.cast "Stab", .pick ["Ruric Thar, Biomagus"]],
  p "Samut, Tyrant of Naktamun" { field := ["Samut, Tyrant of Naktamun", "Bear Cub"], hand := ["Giant Growth"], theirHand := ["Stab"] }
    [.cast "Giant Growth", .pick ["Bear Cub"]] (fun r => [r.pt "Bear Cub" == some (3, 3)]) [.cast "Stab", .pick ["Bear Cub"]],
  p "Tetsuko Umezawa, Fugitive" { field := ["Tetsuko Umezawa, Fugitive", "Savannah Lions", "Bear Cub"], theirs := ["Serra Angel"] } []
    fun r => [!canBlock r "Serra Angel" "Savannah Lions", !canBlock r "Serra Angel" "Tetsuko Umezawa, Fugitive", canBlock r "Serra Angel" "Bear Cub"],
  p "Traxos, Academy Guardian" { hand := ["Opt", "Traxos, Academy Guardian", "Stab"] }
    [.cast "Opt", .resolve, .cast "Traxos, Academy Guardian", .resolve, .cast "Stab", .pick ["Traxos, Academy Guardian"]]
    fun r => [tappedLands r == 4, r.pt "Traxos, Academy Guardian" == some (0, 4), r.has "Traxos, Academy Guardian" .flying, r.has "Traxos, Academy Guardian" .vigilance],
  p "Traxos, Academy Guardian at full price" { hand := ["Bear Cub", "Traxos, Academy Guardian"] }
    [.cast "Bear Cub", .resolve, .cast "Traxos, Academy Guardian"] fun r => [tappedLands r == 6],
  p "Way of the Cryomancer" { hand := ["Way of the Cryomancer", "Stab"], theirs := ["Bear Cub", "Swab Goblin"] }
    [.cast "Way of the Cryomancer", .resolve, .use "Jace" 2, .resolve, .cast "Stab", .pick ["Bear Cub"], .pick ["Swab Goblin"]]
    fun r => [jaceHas r 2, yard r "Bear Cub" == 1, yard r "Swab Goblin" == 1],
  p "Way of the Mind Sculptor" { hand := ["Way of the Mind Sculptor"] } [.cast "Way of the Mind Sculptor", .resolve, .use "Jace" 1]
    fun r => [jaceHas r 2, r.handSize 0 == 2],
  p "Way of the Mind Sculptor and a small cost" { hand := ["Way of the Mind Sculptor"] } [.cast "Way of the Mind Sculptor", .resolve, .use "Jace" 0]
    fun r => [jaceHas r 4, r.handSize 0 == 0],
  p "Yargle, Goliath of Otaria" { field := ["Yargle, Goliath of Otaria"], theirs := ["Serra Angel"] } [.attack ["Yargle, Goliath of Otaria"], .wait .endCombat]
    (fun r => [r.pt "Yargle, Goliath of Otaria" == some (3, 9), damageOn r "Yargle, Goliath of Otaria" == [4], damageOn r "Serra Angel" == [3]])
    [.block [("Serra Angel", "Yargle, Goliath of Otaria")]],
  p "Yuriko, Hope from the Shadows weakens" { hand := ["Yuriko, Hope from the Shadows"], yard := ["Opt", "Forest", "Bear Cub"], theirs := ["Serra Angel"] }
    [.cast "Yuriko, Hope from the Shadows", .pick ["mode 0"], .pick ["Serra Angel"]] fun r => [r.pt "Serra Angel" == some (1, 4)],
  p "Yuriko, Hope from the Shadows surveils" { hand := ["Yuriko, Hope from the Shadows"], library := ["Opt", "Stab"] }
    [.cast "Yuriko, Hope from the Shadows", .pick ["mode 1"], .pick ["Opt", "Stab"]] fun r => [yard r "Opt" == 1, yard r "Stab" == 1]]

/-- What the official rulings say about these cards. -/
private def rulings : List Test := [
  -- each permanent still gets only one activation in the turn, so the second has to wait for the next one
  p "Ruling: Jace's Machinations and one activation each" { hand := ["Jace's Machinations"] } (theirMain ++ [.cast "Jace's Machinations", .resolve, .use "Jace" 0, .resolve, .use "Jace" 0])
    fun r => [jaceHas r 6, r.game.turn == 7],
  -- the enchantment's trigger resolves first and doesn't mind that the spell is countered
  p "Ruling: Plan for All Outcomes and a countered spell" { field := ["Plan for All Outcomes"], hand := ["Opt"], theirHand := ["Precise Redaction", "Countersculpt"] } [.cast "Opt"]
    (fun r => [r.count .battlefield "Jace" (some 0) == 1, r.handSize 0 == 0, yard r "Opt" == 1]) [.cast "Countersculpt", .pick ["mode 1"], .pick ["Opt"]],
  p "Ruling: Plan for All Outcomes misses itself" { hand := ["Plan for All Outcomes", "Opt"] } [.cast "Plan for All Outcomes", .resolve, .cast "Opt"]
    fun r => [onField r "Jace" == 0],
  p "Ruling: Unwind History takes X as 0" { hand := ["Diviner of Victory"], theirs := ["Guiding Hydra"] }
    [.cast "Diviner of Victory", .resolve, .cast "Unwind History", .pick ["Guiding Hydra"]] (fun r => [inHand r "Guiding Hydra" 1 == 1]) (fix := withCounters "Guiding Hydra" .p1p1 5),
  -- unpreparing takes the copy away; without its abilities the creature still has a prepare spell and can be prepared again
  p "Ruling: Infinite Coursework removes the copy" { hand := ["Konstrari Improviser", "Infinite Coursework"] }
    [.cast "Konstrari Improviser", .resolve, .cast "Infinite Coursework", .pick ["Konstrari Improviser"]] fun r => [r.game.exile.isEmpty, r.tapped "Konstrari Improviser"],
  p "Ruling: a creature without abilities can be prepared" { field := ["Hexhaven Dueling Arena"], hand := ["Konstrari Improviser", "Infinite Coursework"] }
    [.cast "Konstrari Improviser", .resolve, .cast "Infinite Coursework", .pick ["Konstrari Improviser"], .resolve, .use "Hexhaven Dueling Arena", .pick ["Konstrari Improviser"], .resolve,
      .cast "Soul Tether"] fun r => [onField r "Heartwood" == 1],
  -- casting it isn't an alternative cost, but reductions count
  p "Ruling: prepare spells can cost less" { field := ["Geist of Saint Thalia"], hand := ["Semester Foreseer"] } [.cast "Semester Foreseer", .resolve, .cast "Peer Review"]
    fun r => [onField r "Cadet" == 1, tappedLands r == 6],
  -- the copy has the chosen mode and wasn't cast, so prowess sees one spell
  p "Ruling: Way of the Cryomancer copies the mode" { field := ["Way of the Cryomancer", "Ajani Resolute", "Cryotheory Adept"], hand := ["Fatehold Charm"] }
    [.use "Ajani Resolute" 1, .resolve, .cast "Fatehold Charm", .pick ["mode 0"]]
    (fun r => [r.handSize 0 == 2, jaceHas r 4, r.pt "Cryotheory Adept" == some (3, 2)]) (fix := loyal "Ajani Resolute" 3),
  -- X was paid for once and the copy has the same X
  p "Ruling: Way of the Cryomancer copies additional costs" { field := ["Way of the Cryomancer", "Ajani Resolute", "Bear Cub"], hand := ["Silence the Echo"], theirs := ["Serra Angel", "Swab Goblin"] }
    [.use "Ajani Resolute" 1, .resolve, .cast "Silence the Echo", .pick ["mode 0"], .pick ["Serra Angel"], .pick ["Bear Cub"], .pick ["Swab Goblin"]]
    (fun r => [yard r "Serra Angel" == 1, yard r "Swab Goblin" == 1, tappedLands r == 2]) (fix := loyal "Ajani Resolute" 3),
  -- the extra card is drawn first and counts for the ability's X
  p "Ruling: Way of the Mind Sculptor draws before the ability resolves" { field := ["Way of the Mind Sculptor", "The Theorist, Jace Beleren", "Bear Cub"] }
    [.use "The Theorist, Jace Beleren" 2] (fun r => [r.handSize 0 == 4, r.pt "Bear Cub" == some (6, 6)]) (fix := loyal "The Theorist, Jace Beleren" 6),
  -- a blocked creature stays blocked
  p "Ruling: Tetsuko Umezawa, Fugitive comes too late after blocks" { field := ["Tetsuko Umezawa, Fugitive", "Bear Cub"], hand := ["Perfected Theory"], theirs := ["Savannah Lions"] }
    [.attack ["Bear Cub"], .wait .declareBlockers, .cast "Perfected Theory", .pick ["mode 0"], .pick ["Bear Cub"], .wait .main2]
    (fun r => [r.life 1 == 20, yard r "Bear Cub" == 1, yard r "Savannah Lions" == 1]) [.block [("Savannah Lions", "Bear Cub")]],
  -- triggers happen and resolve although nobody can respond
  p "Ruling: Samut, Tyrant of Naktamun and triggers" { field := ["Samut, Tyrant of Naktamun", "Cryotheory Adept"], hand := ["Opt"], theirs := ["Gideon the Oathless"] } [.cast "Opt"]
    fun r => [r.pt "Cryotheory Adept" == some (3, 2), r.handSize 0 == 1]]

def blue : List Test := common ++ uncommon ++ legends ++ rulings

end MTG.Test.FRA
