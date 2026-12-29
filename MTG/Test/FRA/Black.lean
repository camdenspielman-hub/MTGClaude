import MTG.Test.LorwynRulings

/-! # Scenarios for Reality Fracture: black cards -/

namespace MTG.Test.FRA
open MTG.Cards

/-- There is one Jace token, with this many loyalty counters. -/
private def jaceHas (r : Result) (n : Nat) : Bool := onField r "Jace" == 1 && r.counters "Jace" .loyalty == n
private def loyal (n : String) (k : Nat) : Game → Game := withCounters n .loyalty k
private def opts (n : Nat) : List String := List.replicate n "Opt"
/-- Two of your creatures attack, two of theirs block, and all four die. -/
private def massacre : List Say := [.attack ["Bear Cub", "Swab Goblin"], .wait .endCombat]
private def massacre' : List Say := [.block [("Savannah Lions", "Bear Cub"), ("Thornweald Archer", "Swab Goblin")]]

private def common : List Test := [
  p "Apex Witchstalker" { hand := ["Apex Witchstalker"] } [.cast "Apex Witchstalker"] fun r => [r.life 0 == 22, r.has "Apex Witchstalker" .menace],
  p "Apex Witchstalker dies" { field := ["Apex Witchstalker"], hand := ["Hero's Downfall"] } [.cast "Hero's Downfall", .pick ["Apex Witchstalker"]]
    fun r => [r.life 0 == 22, yard r "Apex Witchstalker" == 1],
  p "Apex Witchstalker, cycled" { hand := ["Apex Witchstalker"], library := ["Bear Cub", "Swamp"] } [.use "Apex Witchstalker", .pick ["Swamp"]]
    fun r => [inHand r "Swamp" == 1, yard r "Apex Witchstalker" == 1, r.life 0 == 20, tappedLands r == 2],
  p "Bloodline Recollector and Ancestral Craving" { field := ["Bloodline Recollector", "Bear Cub", "Swab Goblin"], theirs := ["Savannah Lions", "Thornweald Archer"] }
    (massacre ++ [.wait .endStep, .cast "Ancestral Craving", .pick ["player 1"]]) (fun r => [r.handSize 1 == 3, r.life 1 == 17]) massacre',
  { p "Bloodline Recollector after two deaths" { field := ["Bloodline Recollector"], hand := ["Stab", "Stab"], theirs := ["Savannah Lions", "Swab Goblin"] }
      [.cast "Stab", .pick ["Savannah Lions"], .resolve, .cast "Stab", .pick ["Swab Goblin"], .resolve, .cast "Ancestral Craving"]
      fun r => [yard r "Savannah Lions" == 1, yard r "Swab Goblin" == 1, r.life 0 == 20] with unfinished := true },
  p "Break Under Pressure" { hand := ["Break Under Pressure"], theirs := ["Bear Cub", "Serra Angel", "Phyrexian Arena"] } [.cast "Break Under Pressure"]
    fun r => [yard r "Serra Angel" == 1, onField r "Bear Cub" == 1, r.life 0 == 22],
  p "Break Under Pressure, two of the same mana value" { hand := ["Break Under Pressure"], theirs := ["Bear Cub", "Serra Angel", "Herald of Faith"] }
    [.cast "Break Under Pressure"] (fun r => [yard r "Herald of Faith" == 1, onField r "Serra Angel" == 1]) [.pick ["Herald of Faith"]],
  p "Cast Away Doubt" { hand := ["Cast Away Doubt"] } [.cast "Cast Away Doubt"] fun r => [r.handSize 0 == 2, r.life 0 == 18, r.life 1 == 18],
  p "Dark Matter Manipulator" { hand := ["Dark Matter Manipulator"], yard := opts 4 } [.cast "Dark Matter Manipulator"]
    fun r => [r.pt "Dark Matter Manipulator" == some (3, 2), (r.game.player 0).graveyard.length == 7],
  p "Dark Matter Manipulator with fourteen and six cards" { field := ["Dark Matter Manipulator"], yard := opts 14, theirs := ["Dark Matter Manipulator"], theirYard := opts 6 } []
    fun r => [((r.named .battlefield "Dark Matter Manipulator").map fun o => (r.game.env.chars o).power) == [some 5, some 1]],
  p "Darklight Phoenix" { hand := ["Stab", "Stab"], yard := ["Darklight Phoenix"], theirs := ["Savannah Lions", "Swab Goblin"] }
    [.cast "Stab", .pick ["Savannah Lions"], .resolve, .cast "Stab", .pick ["Swab Goblin"], .wait .beginCombat, .attack ["Darklight Phoenix"], .wait .endCombat]
    fun r => [r.life 1 == 17, r.has "Darklight Phoenix" .flying],
  p "Darklight Phoenix after one death" { hand := ["Stab"], yard := ["Darklight Phoenix"], theirs := ["Savannah Lions"] }
    [.cast "Stab", .pick ["Savannah Lions"], .wait .main2] fun r => [yard r "Darklight Phoenix" == 1],
  p "Extended Absence" { hand := ["Extended Absence"], theirs := ["Serra Angel"] } [.cast "Extended Absence", .pick ["Serra Angel"]]
    fun r => [exiled r "Serra Angel" == 1, r.life 1 == 19, r.life 0 == 21],
  -- BUG Extrapolate the Impossible
  -- p "Extrapolate the Impossible" { hand := ["Extrapolate the Impossible"] } [.cast "Extrapolate the Impossible", .pick ["Opt"], .pick ["Stab"]]
  --   (fun r => [inHand r "Stab" == 1, r.handSize 0 == 1, (r.game.player 0).outside.length == 1]) [.pick ["Stab"]]
  --   (fun g => (g.addOutside 0 (c "Opt")).addOutside 0 (c "Stab")),
  p "Extrapolate the Impossible with one name" { hand := ["Extrapolate the Impossible"] } [.cast "Extrapolate the Impossible"]
    (fun r => [r.handSize 0 == 0, (r.game.player 0).outside.length == 2]) (fix := fun g => (g.addOutside 0 (c "Opt")).addOutside 0 (c "Opt")),
  p "Lich's Relic" { field := ["Bear Cub"], hand := ["Lich's Relic"], theirs := ["Serra Angel"] }
    [.cast "Lich's Relic", .yes, .pick ["Serra Angel"], .resolve, .use "Lich's Relic", .pick ["Bear Cub"]]
    fun r => [yard r "Serra Angel" == 1, r.pt "Bear Cub" == some (4, 3), tappedLands r == 5],
  p "Lich's Relic, not paid" { hand := ["Lich's Relic"], theirs := ["Serra Angel"] } [.cast "Lich's Relic", .no]
    fun r => [onField r "Serra Angel" == 1, tappedLands r == 1],
  p "Multiply by Zero" { hand := ["Multiply by Zero"], theirs := ["Serra Angel"] } [.cast "Multiply by Zero", .pick ["Serra Angel"]] fun r => [yard r "Serra Angel" == 1],
  p "Multiply by Zero and a counter" { hand := ["Multiply by Zero"], theirs := ["Serra Angel"] } [.cast "Multiply by Zero", .pick ["Serra Angel"]]
    (fun r => [r.pt "Serra Angel" == some (1, 1)]) (fix := withCounters "Serra Angel" .p1p1 1),
  p "Overwrite the Multiverse" { field := ["Bear Cub", "Phyrexian Arena"], hand := ["Overwrite the Multiverse"], theirs := ["Serra Angel", "Savannah Lions"] }
    [.cast "Overwrite the Multiverse"] fun r => [exiled r "Bear Cub" == 1, exiled r "Serra Angel" == 1, exiled r "Savannah Lions" == 1, jaceHas r 3],
  p "Rampart Hunter" { field := ["Bear Cub"], hand := ["Rampart Hunter"] } [.cast "Rampart Hunter", .pick ["Bear Cub"]]
    fun r => [r.pt "Bear Cub" == some (4, 4), r.has "Bear Cub" .deathtouch, r.has "Rampart Hunter" .deathtouch, r.pt "Rampart Hunter" == some (3, 3)],
  p "Rank Rat" { hand := ["Rank Rat", "Opt"], theirHand := ["Stab"] } [.cast "Rank Rat"] fun r => [yard r "Stab" == 1, inHand r "Opt" == 1]]

private def uncommon : List Test := [
  p "Rewrite Regrets" { hand := ["Rewrite Regrets"], yard := ["Zetalpa, Primal Dawn", "Serra Angel"] } [.cast "Rewrite Regrets", .pick ["Serra Angel"]]
    fun r => [onField r "Serra Angel" == 1, jaceHas r 2],
  p "Rewrite Regrets and a planeswalker" { hand := ["Rewrite Regrets"], yard := ["Ajani, Caller of the Pride"] } [.cast "Rewrite Regrets", .pick ["Ajani, Caller of the Pride"]]
    fun r => [r.counters "Ajani, Caller of the Pride" .loyalty == 4],
  { p "Rewrite Regrets, too expensive" { hand := ["Rewrite Regrets"], yard := ["Zetalpa, Primal Dawn"] } [.cast "Rewrite Regrets"]
      fun r => [yard r "Zetalpa, Primal Dawn" == 1] with unfinished := true },
  p "Rise of the Deathbringer draws" { field := ["Bear Cub", "Serra Angel"], hand := ["Rise of the Deathbringer"] } [.cast "Rise of the Deathbringer", .pick ["mode 0"]]
    fun r => [r.handSize 0 == 4, r.life 0 == 16],
  p "Rise of the Deathbringer shrinks" { field := ["Bear Cub"], hand := ["Rise of the Deathbringer"], theirs := ["Serra Angel"] }
    [.cast "Rise of the Deathbringer", .pick ["mode 1"]] fun r => [yard r "Bear Cub" == 1, r.pt "Serra Angel" == some (1, 1)],
  p "Sanctum Lurker" { hand := ["Sanctum Lurker"] } [.cast "Sanctum Lurker", .resolve, .use "Jace" 0] fun r => [jaceHas r 0],
  p "Sanctum Lurker leaves" { hand := ["Sanctum Lurker", "Stab"] } [.cast "Sanctum Lurker", .resolve, .use "Jace" 0, .resolve, .cast "Stab", .pick ["Sanctum Lurker"]]
    fun r => [onField r "Jace" == 0],
  p "Sanctum Lurker's planeswalkers" { hand := ["Sanctum Lurker"] } [.cast "Sanctum Lurker", .resolve, .use "Jace" 1]
    fun r => [jaceHas r 3, r.life 0 == 21, r.life 1 == 19],
  p "Screeching Soulbreaker" { field := ["Screeching Soulbreaker"] } [.attack ["Screeching Soulbreaker"], .wait .endCombat]
    fun r => [r.life 1 == 18, r.life 0 == 21, r.has "Screeching Soulbreaker" .flying],
  p "Silence the Echo with a sacrifice" { field := ["Savannah Lions"], hand := ["Silence the Echo"], theirs := ["Serra Angel"] }
    [.cast "Silence the Echo", .pick ["mode 0"], .pick ["Serra Angel"], .pick ["Savannah Lions"]]
    fun r => [yard r "Serra Angel" == 1, yard r "Savannah Lions" == 1, tappedLands r == 2],
  p "Silence the Echo with mana" { field := ["Savannah Lions"], hand := ["Silence the Echo"], theirs := ["Serra Angel"] }
    [.cast "Silence the Echo", .pick ["mode 1"], .pick ["Serra Angel"]]
    fun r => [yard r "Serra Angel" == 1, onField r "Savannah Lions" == 1, tappedLands r == 5],
  p "Solve for Disappointment" { hand := ["Solve for Disappointment"], theirHand := ["Opt", "Bear Cub", "Forest", "Serra Angel"] }
    [.cast "Solve for Disappointment", .pick ["player 1"], .pick ["Serra Angel"]] fun r => [yard r "Serra Angel" == 1, r.handSize 1 == 3, jaceHas r 1],
  p "Solve for Disappointment finds nothing" { hand := ["Solve for Disappointment"], theirHand := ["Opt", "Forest"] }
    [.cast "Solve for Disappointment", .pick ["player 1"]] fun r => [r.handSize 1 == 2, jaceHas r 1],
  p "Terminal Criticism" { hand := ["Terminal Criticism"], theirs := ["Serra Angel", "Swab Goblin"] } [.cast "Terminal Criticism", .pick ["Swab Goblin"]]
    fun r => [yard r "Swab Goblin" == 1, r.life 0 == 21],
  { p "Terminal Criticism needs blue or red" { hand := ["Terminal Criticism"], theirs := ["Serra Angel"] } [.cast "Terminal Criticism"]
      fun r => [onField r "Serra Angel" == 1] with unfinished := true },
  p "Theoretical Necromancer" { yard := ["Theoretical Necromancer", "Bear Cub"] } [.use "Theoretical Necromancer", .pick ["Bear Cub"]]
    fun r => [inHand r "Bear Cub" == 1, exiled r "Theoretical Necromancer" == 1],
  { p "Theoretical Necromancer alone" { yard := ["Theoretical Necromancer", "Opt"] } [.use "Theoretical Necromancer"]
      fun r => [yard r "Theoretical Necromancer" == 1] with unfinished := true },
  p "Void Extrapolator and Omit Variables" { hand := ["Void Extrapolator"], yard := opts 4 } [.cast "Void Extrapolator", .resolve, .cast "Omit Variables"]
    fun r => [r.pt "Void Extrapolator" == some (3, 3), (r.game.player 0).graveyard.length == 7],
  p "Void Extrapolator with six cards" { field := ["Void Extrapolator"], yard := opts 6 } [] fun r => [r.pt "Void Extrapolator" == some (2, 2)],
  p "Vraska's Final Mercy destroys" { hand := ["Vraska's Final Mercy"], theirs := ["Serra Angel"] } [.cast "Vraska's Final Mercy", .pick ["mode 0"], .pick ["Serra Angel"]]
    fun r => [r.life 0 == 18, yard r "Serra Angel" == 1],
  p "Vraska's Final Mercy empowers" { hand := ["Vraska's Final Mercy"] } [.cast "Vraska's Final Mercy", .pick ["mode 1"]] fun r => [r.life 0 == 18, jaceHas r 6]]

private def legends : List Test := [
  p "Danitha, Spear of Agony" { field := ["Danitha, Spear of Agony", "Bear Cub"], hand := ["Stab", "Solve for Disappointment", "Moment of Triumph"], theirs := ["Swab Goblin"] }
    [.cast "Stab", .pick ["Swab Goblin"], .resolve, .cast "Solve for Disappointment", .pick ["player 1"], .resolve, .cast "Moment of Triumph", .pick ["Bear Cub"]]
    fun r => [r.pt "Danitha, Spear of Agony" == some (4, 4), r.has "Danitha, Spear of Agony" .firstStrike],
  p "Danitha, Spear of Agony and cards in a graveyard" { field := ["Danitha, Spear of Agony"], hand := ["Macabre Waltz"], yard := ["Bear Cub"] }
    [.cast "Macabre Waltz", .pick ["Bear Cub"]] fun r => [r.pt "Danitha, Spear of Agony" == some (2, 2)],
  p "Gallia, Tragic Host" { yard := ["Gallia, Tragic Host", "Bear Cub", "Opt"] } [.use "Gallia, Tragic Host"]
    fun r => [r.pt "Gallia, Tragic Host" == some (3, 2), r.tapped "Gallia, Tragic Host", r.has "Gallia, Tragic Host" .menace, exiled r "Bear Cub" == 1, yard r "Opt" == 1],
  p "Gallia, Tragic Host alone" { yard := ["Gallia, Tragic Host", "Opt"] } [.use "Gallia, Tragic Host"]
    fun r => [yard r "Gallia, Tragic Host" == 1, tappedLands r == 0],
  p "Garruk, Veiled Butcher exiles" { field := ["Garruk, Veiled Butcher", "Savannah Lions"], hand := ["Stab", "Stab"], theirs := ["Swab Goblin"] }
    [.cast "Stab", .pick ["Swab Goblin"], .resolve, .cast "Stab", .pick ["Savannah Lions"]]
    (fun r => [exiled r "Swab Goblin" == 1, yard r "Savannah Lions" == 1]) (fix := loyal "Garruk, Veiled Butcher" 5),
  p "Garruk, Veiled Butcher, +2" { field := ["Garruk, Veiled Butcher"], theirs := ["Serra Angel"] } [.use "Garruk, Veiled Butcher" 0, .pick ["Serra Angel"], .wait .endStep, .wait .upkeep]
    (fun r => [r.pt "Serra Angel" == some (0, 3), r.counters "Garruk, Veiled Butcher" .loyalty == 7]) (fix := loyal "Garruk, Veiled Butcher" 5),
  p "Garruk, Veiled Butcher, +2 is over" { field := ["Garruk, Veiled Butcher"], theirs := ["Serra Angel"] } ([.use "Garruk, Veiled Butcher" 0, .pick ["Serra Angel"]] ++ nextMain)
    (fun r => [r.pt "Serra Angel" == some (4, 4)]) (fix := loyal "Garruk, Veiled Butcher" 5),
  p "Garruk, Veiled Butcher, −2" { field := ["Garruk, Veiled Butcher", "Bear Cub"], theirs := ["Serra Angel"] } [.use "Garruk, Veiled Butcher" 1]
    (fun r => [yard r "Bear Cub" == 1, exiled r "Serra Angel" == 1, r.pt "Beast" == some (4, 4), r.has "Beast" .trample]) (fix := loyal "Garruk, Veiled Butcher" 5),
  p "Garruk, Veiled Butcher, −2, without a creature" { field := ["Garruk, Veiled Butcher"], theirs := ["Serra Angel"] } [.use "Garruk, Veiled Butcher" 1]
    (fun r => [exiled r "Serra Angel" == 1, onField r "Beast" == 0]) (fix := loyal "Garruk, Veiled Butcher" 5),
  p "Garruk, Veiled Butcher, −3" { field := ["Garruk, Veiled Butcher"], theirHand := ["Opt", "Forest"] } [.use "Garruk, Veiled Butcher" 2]
    (fun r => [r.handSize 1 == 0, r.handSize 0 == 1]) (fix := loyal "Garruk, Veiled Butcher" 5),
  p "Garruk, Veiled Butcher, −3, two spells" { field := ["Garruk, Veiled Butcher"], theirHand := ["Opt", "Forest", "Stab"] } [.use "Garruk, Veiled Butcher" 2]
    (fun r => [inHand r "Forest" 1 == 1, r.handSize 0 == 0]) [.pick ["Opt", "Stab"]] (loyal "Garruk, Veiled Butcher" 5),
  p "Gideon the Oathless" { field := ["Gideon the Oathless"], hand := ["Bear Cub"], theirs := ["Ajani, Caller of the Pride"], theirHand := ["Spectral Sailor"] }
    [.cast "Bear Cub", .wait .upkeep, .wait .main2] (fun r => [r.life 1 == 18, r.life 0 == 20])
    [.cast "Spectral Sailor", .wait .main1 true, .use "Ajani, Caller of the Pride" 0] (loyal "Ajani, Caller of the Pride" 4),
  p "Gideon the Oathless, ward" { field := ["Gideon the Oathless"], theirHand := ["Hero's Downfall", "Opt"] } []
    (fun r => [onField r "Gideon the Oathless" == 1, inHand r "Opt" 1 == 1]) [.cast "Hero's Downfall", .pick ["Gideon the Oathless"], .no],
  p "Gideon the Oathless, ward is paid" { field := ["Gideon the Oathless"], theirHand := ["Hero's Downfall", "Opt"] } []
    (fun r => [yard r "Gideon the Oathless" == 1, yard r "Opt" == 1]) [.cast "Hero's Downfall", .pick ["Gideon the Oathless"], .yes],
  p "Liliana the Repentant" { field := ["Liliana the Repentant"], hand := ["Bear Cub"], theirHand := ["Spectral Sailor"] } [.cast "Bear Cub"]
    (fun r => [yard r "Wastes" == 2]) [.cast "Spectral Sailor"],
  p "Liliana the Repentant, exhaust" { field := ["Liliana the Repentant"], yard := ["Serra Angel", "Opt"] } [.use "Liliana the Repentant", .pick ["Serra Angel"]]
    fun r => [onField r "Serra Angel" == 1, r.pt "Liliana the Repentant" == some (3, 3), yard r "Wastes" == 2],
  { p "Liliana the Repentant is exhausted" { field := ["Liliana the Repentant"], yard := ["Serra Angel", "Bear Cub"] }
      [.use "Liliana the Repentant", .pick ["Serra Angel"], .resolve, .use "Liliana the Repentant"]
      fun r => [yard r "Bear Cub" == 1] with unfinished := true },
  p "Loot, the Anomaly" { field := ["Loot, the Anomaly"] } [.attack ["Loot, the Anomaly"], .wait .endCombat]
    fun r => [r.life 1 == 18, r.pt "Loot, the Anomaly" == some (-2, 4)],
  p "Loot, the Anomaly with threshold" { field := ["Loot, the Anomaly", "Savannah Lions"], yard := opts 7 }
    [.use "Loot, the Anomaly", .pick ["Savannah Lions"], .resolve, .attack ["Loot, the Anomaly"], .wait .endCombat]
    fun r => [r.life 1 == 16, r.pt "Loot, the Anomaly" == some (-4, 4), yard r "Savannah Lions" == 1],
  { p "Loot, the Anomaly without threshold" { field := ["Loot, the Anomaly", "Savannah Lions"], yard := opts 6, noLands := true } [.use "Loot, the Anomaly"]
      fun r => [onField r "Savannah Lions" == 1] with unfinished := true },
  p "Loot, the Anomaly made positive" { field := ["Loot, the Anomaly"], hand := ["Giant Growth"] }
    [.cast "Giant Growth", .pick ["Loot, the Anomaly"], .resolve, .attack ["Loot, the Anomaly"], .wait .endCombat] fun r => [r.life 1 == 19],
  p "Mabel, Bitter Recluse" { hand := ["Mabel, Bitter Recluse"], theirs := ["Ajani Resolute"] } [.cast "Mabel, Bitter Recluse", .pick ["Ajani Resolute"], .pick ["Ajani Resolute"], .pick ["Ajani Resolute"], .pick ["Ajani Resolute"]]
    (fun r => [r.counters "Ajani Resolute" .loyalty == 1, r.has "Mabel, Bitter Recluse" .deathtouch]) (fix := loyal "Ajani Resolute" 4)]

private def legends2 : List Test := [
  p "Massacre Girl, Most Wanted" { field := ["Massacre Girl, Most Wanted", "Savannah Lions"], hand := ["Stab"] }
    [.cast "Stab", .pick ["Savannah Lions"], .pick ["player 1"]]
    fun r => [r.life 0 == 21, r.life 1 == 19, r.pt "Massacre Girl, Most Wanted" == some (5, 5)],
  p "Massacre Girl, Most Wanted in combat" { field := ["Massacre Girl, Most Wanted", "Savannah Lions"], hand := ["Cast Away Doubt"] }
    [.attack ["Savannah Lions"], .wait .main2, .cast "Cast Away Doubt"] fun r => [r.life 1 == 16, r.pt "Massacre Girl, Most Wanted" == some (5, 5)],
  p "Proft, Sinister Mastermind" { hand := ["Proft, Sinister Mastermind"], yard := opts 7 } [.cast "Proft, Sinister Mastermind"]
    fun r => [r.pt "Proft, Sinister Mastermind" == some (5, 5), r.has "Proft, Sinister Mastermind" .menace],
  { p "Proft, Sinister Mastermind, too early" { hand := ["Proft, Sinister Mastermind"], yard := opts 6 } [.cast "Proft, Sinister Mastermind"]
      fun r => [inHand r "Proft, Sinister Mastermind" == 1] with unfinished := true },
  p "Proft, Sinister Mastermind, discarded" { hand := ["Proft, Sinister Mastermind"], theirs := ["Serra Angel"] } [.use "Proft, Sinister Mastermind", .pick ["Serra Angel"]]
    fun r => [r.pt "Serra Angel" == some (1, 3), yard r "Proft, Sinister Mastermind" == 1, tappedLands r == 1],
  p "Teyo, Diamondblade Mage and a creature" { field := ["Bear Cub"], hand := ["Teyo, Diamondblade Mage"] }
    [.wait .beginCombat, .cast "Teyo, Diamondblade Mage", .pick ["Bear Cub"]] fun r => [r.pt "Bear Cub" == some (3, 3), r.has "Bear Cub" .deathtouch],
  p "Teyo, Diamondblade Mage and a planeswalker" { field := ["Ajani Resolute"], hand := ["Teyo, Diamondblade Mage"] } [.cast "Teyo, Diamondblade Mage", .pick ["Ajani Resolute"]]
    (fun r => [r.counters "Ajani Resolute" .loyalty == 3, r.counters "Ajani Resolute" .p1p1 == 0]) (fix := loyal "Ajani Resolute" 2),
  p "Tinybones, Pocket Nuisance" { hand := ["Tinybones, Pocket Nuisance", "Opt"], theirHand := ["Stab"] } [.cast "Tinybones, Pocket Nuisance"]
    fun r => [yard r "Stab" == 1, inHand r "Opt" == 1, r.life 1 == 19],
  p "Tinybones, Pocket Nuisance and two cards at once" { field := ["Tinybones, Pocket Nuisance", "Garruk, Veiled Butcher"], theirHand := ["Stab", "Opt"] }
    [.use "Garruk, Veiled Butcher" 2] (fun r => [r.handSize 1 == 0, r.life 1 == 19]) (fix := loyal "Garruk, Veiled Butcher" 5),
  p "Way of the Deathbringer" { field := ["Savannah Lions"], hand := ["Way of the Deathbringer"] }
    [.cast "Way of the Deathbringer", .resolve, .use "Jace" 2, .yes, .pick ["Savannah Lions"]]
    fun r => [jaceHas r 3, yard r "Savannah Lions" == 1, r.pt "Beast" == some (4, 4)],
  p "Way of the Deathbringer, nothing sacrificed" { field := ["Savannah Lions"], hand := ["Way of the Deathbringer"] }
    [.cast "Way of the Deathbringer", .resolve, .use "Jace" 2, .no] fun r => [jaceHas r 3, onField r "Savannah Lions" == 1, onField r "Beast" == 0],
  p "Way of the Necromancer" { field := ["Savannah Lions", "Ajani Resolute"], hand := ["Way of the Necromancer", "Stab", "Stab"], theirs := ["Swab Goblin"] }
    [.cast "Way of the Necromancer", .resolve, .cast "Stab", .pick ["Savannah Lions"], .resolve, .cast "Stab", .pick ["Swab Goblin"]]
    (fun r => [jaceHas r 3, r.counters "Ajani Resolute" .loyalty == 3, yard r "Swab Goblin" == 1]) (fix := loyal "Ajani Resolute" 2),
  p "Winter, Tormented Loner" { field := ["Savannah Lions"], hand := ["Winter, Tormented Loner"], theirs := ["Serra Angel", "Swab Goblin"] }
    [.cast "Winter, Tormented Loner", .yes, .pick ["Savannah Lions"]]
    (fun r => [yard r "Swab Goblin" == 1, onField r "Serra Angel" == 1, r.pt "Winter, Tormented Loner" == some (1, 3)]) [.pick ["Swab Goblin"]],
  p "Winter, Tormented Loner's graveyard" { hand := ["Winter, Tormented Loner"], yard := ["Bear Cub", "Ajani Resolute", "Opt"], theirs := ["Swab Goblin"] }
    [.cast "Winter, Tormented Loner", .no] fun r => [r.pt "Winter, Tormented Loner" == some (2, 3), onField r "Swab Goblin" == 1],
  p "Yargle, Glutton of Urborg" { field := ["Yargle, Glutton of Urborg"] } [.attack ["Yargle, Glutton of Urborg"], .wait .endCombat] fun r => [r.life 1 == 11]]

/-- What the official rulings say about these cards. -/
private def rulings : List Test := [
  -- it targets only the player, so hexproof doesn't help; creatures and planeswalkers are one group
  p "Ruling: Break Under Pressure and hexproof" { hand := ["Break Under Pressure"], theirs := ["Bear Cub", "The Theorist, Jace Beleren", "Ruric Thar, Magecrusher"] } [.cast "Break Under Pressure"]
    (fun r => [yard r "Ruric Thar, Magecrusher" == 1, onField r "The Theorist, Jace Beleren" == 1, onField r "Bear Cub" == 1]) (fix := loyal "The Theorist, Jace Beleren" 3),
  p "Ruling: Break Under Pressure takes a planeswalker" { hand := ["Break Under Pressure"], theirs := ["Bear Cub", "The Theorist, Jace Beleren"] } [.cast "Break Under Pressure"]
    (fun r => [yard r "The Theorist, Jace Beleren" == 1, onField r "Bear Cub" == 1]) (fix := loyal "The Theorist, Jace Beleren" 3),
  p "Ruling: Break Under Pressure looks as it resolves" { hand := ["Break Under Pressure"], theirs := ["Bear Cub", "Serra Angel"], theirHand := ["Unsummon"] } [.cast "Break Under Pressure"]
    (fun r => [yard r "Bear Cub" == 1, inHand r "Serra Angel" 1 == 1]) [.cast "Unsummon", .pick ["Serra Angel"]],
  -- setting power and toughness wins over an ability that defines them
  p "Ruling: Multiply by Zero and a defined power" { hand := ["Multiply by Zero"], theirs := ["Fblthp, Knows the Way"] } [.cast "Multiply by Zero", .pick ["Fblthp, Knows the Way"]]
    (fun r => [yard r "Fblthp, Knows the Way" == 0, r.pt "Fblthp, Knows the Way" == some (1, 1)]) (fix := withCounters "Fblthp, Knows the Way" .p1p1 1),
  p "Ruling: Sanctum Lurker and a planeswalker without loyalty" { field := ["Sanctum Lurker", "Ajani Resolute"] } [.use "Ajani Resolute" 1]
    (fun r => [r.life 1 == 19, r.life 0 == 21, r.counters "Ajani Resolute" .loyalty == 3]) (fix := loyal "Ajani Resolute" 0),
  -- the real power is −2, so no damage; in combat toughness is used
  p "Ruling: Loot, the Anomaly deals no damage equal to a negative power" { field := ["Loot, the Anomaly"], hand := ["Compel Brutality"], theirs := ["Savannah Lions"] }
    [.cast "Compel Brutality", .pick ["mode 0"], .pick ["Loot, the Anomaly"], .pick ["Savannah Lions"]] fun r => [onField r "Savannah Lions" == 1, damageOn r "Savannah Lions" == [0]],
  p "Ruling: Loot, the Anomaly uses toughness when told to" { field := ["Loot, the Anomaly", "Ghalta the Immovable"] } [.attack ["Loot, the Anomaly"], .wait .main2] fun r => [r.life 1 == 16],
  p "Ruling: Danitha, Spear of Agony counts a spell once" { field := ["Danitha, Spear of Agony"], hand := ["Predictive Preparations"], theirs := ["Bear Cub", "Serra Angel"], theirHand := ["Countersculpt"] }
    [.cast "Predictive Preparations", .pick ["Bear Cub", "Serra Angel"]] (fun r => [r.counters "Danitha, Spear of Agony" .p1p1 == 1, r.pt "Bear Cub" == some (2, 2)])
    [.cast "Countersculpt", .pick ["mode 1"], .pick ["Predictive Preparations"]],
  p "Ruling: Proft, Sinister Mastermind needs seven other cards" { field := ["Proft, Sinister Mastermind"], yard := List.replicate 6 "Opt", hand := ["Proft, Sinister Mastermind"] }
    [.use "Proft, Sinister Mastermind", .pick ["Proft, Sinister Mastermind"]] fun r => [r.pt "Proft, Sinister Mastermind" == some (2, 4), yard r "Proft, Sinister Mastermind" == 1]]

def black : List Test := common ++ uncommon ++ legends ++ legends2 ++ rulings

end MTG.Test.FRA
