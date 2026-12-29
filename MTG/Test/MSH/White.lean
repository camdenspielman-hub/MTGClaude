import MTG.Test.MSH.Common

/-! # Scenarios for Marvel Super Heroes: white cards -/

namespace MTG.Test.MSH
open MTG.Cards

private def white1 : List Test := [
  p "Agent 13, Sharon Carter" { field := ["Agent 13, Sharon Carter", "Bear Cub"] } [.attack ["Bear Cub"], .wait .endCombat]
    fun r => [onField r "Clue" == 1, r.life 1 == 18],
  p "Agent 13 and two attackers" { field := ["Agent 13, Sharon Carter", "Bear Cub"] } [.attack ["Bear Cub", "Agent 13, Sharon Carter"], .wait .endCombat]
    fun r => [onField r "Clue" == 0, r.life 1 == 15],
  p "Agent Maria Hill" { field := ["Agent Maria Hill"], hand := ["Cruel Alliance"], theirs := ["Serra Angel"] }
    [.cast "Cruel Alliance", .yes, .pick ["Serra Angel"], .pick ["Agent Maria Hill"]]
    fun r => [exiled r "Serra Angel" == 1, r.life 0 == 23, r.pt "Agent Maria Hill" == some (3, 2), r.tapped "Agent Maria Hill", r.handSize 0 == 1],
  p "Agent Maria Hill attacks" { field := ["Agent Maria Hill"] } [.attack ["Agent Maria Hill"], .wait .endCombat]
    fun r => [r.pt "Agent Maria Hill" == some (2, 1), r.tapped "Agent Maria Hill", r.handSize 0 == 0],
  p "Agent of Atlas" { field := ["Agent of Atlas"], hand := ["Opt", "Bear Cub"] } [.cast "Bear Cub", .resolve, .cast "Opt"]
    fun r => [r.pt "Agent of Atlas" == some (3, 3)],
  p "Agent Phil Coulson" { field := ["Agent Phil Coulson", "Agent of Atlas", "Bear Cub"], theirs := ["Agent 13, Sharon Carter"] } [.use "Agent Phil Coulson"]
    fun r => [r.pt "Agent of Atlas" == some (3, 3), r.pt "Bear Cub" == some (2, 2), r.pt "Agent Phil Coulson" == some (2, 2),
      r.pt "Agent 13, Sharon Carter" == some (3, 2), r.has "Agent Phil Coulson" .vigilance],
  p "Agents of S.H.I.E.L.D." { field := ["Agents of S.H.I.E.L.D.", "Bear Cub"] } [.attack ["Bear Cub"], .wait .endCombat]
    fun r => [r.life 1 == 17, r.pt "Bear Cub" == some (3, 3)],
  p "Agents of S.H.I.E.L.D. and two attackers" { field := ["Agents of S.H.I.E.L.D.", "Bear Cub"] } [.attack ["Bear Cub", "Agents of S.H.I.E.L.D."], .wait .endCombat]
    fun r => [r.life 1 == 16],
  p "Avengers Assemble!, a Hero attacks" { field := ["Avengers Assemble!", "Agent of Atlas", "Bear Cub"] }
    [.attack ["Agent of Atlas"], .wait .endStep, .wait .upkeep]
    fun r => [r.life 1 == 16, r.pt "Agent of Atlas" == some (4, 4), r.pt "Bear Cub" == some (2, 2), r.handSize 0 == 1],
  p "Avengers Assemble!, another creature attacks" { field := ["Avengers Assemble!", "Agent of Atlas", "Bear Cub"] }
    [.attack ["Bear Cub"], .wait .endStep, .wait .upkeep] fun r => [r.life 1 == 18, r.handSize 0 == 0],
  p "Avengers Assemble!, a Hero enters in the other player's turn" { hand := ["Avengers Assemble!", "Night Nurse, Healer of Heroes"] }
    (theirMain ++ [.cast "Night Nurse, Healer of Heroes", .resolve, .cast "Avengers Assemble!", .wait .endStep, .wait .upkeep])
    fun r => [r.game.turn == 7, r.game.step == .draw, r.handSize 0 == 2, r.pt "Night Nurse, Healer of Heroes" == some (4, 3)],
  p "Borough Backup" { hand := ["Borough Backup"] } [.cast "Borough Backup"]
    fun r => [onField r "Hero" == 2, r.pt "Hero" == some (3, 2), r.has "Hero" .vigilance, hasType r "Hero" .hero],
  p "Borough Backup, landcycling" { hand := ["Borough Backup"], library := ["Bear Cub", "Cryptic Caves", "Island"] } [.use "Borough Backup", .pick ["Island"]]
    fun r => [inHand r "Island" == 1, yard r "Borough Backup" == 1, tappedLands r == 2],
  p "Brave Brawler, new" { hand := ["Brave Brawler"] } [.cast "Brave Brawler", .resolve, .use "Brave Brawler"]
    fun r => [r.pt "Brave Brawler" == some (4, 3), tappedLands r == 5, r.has "Brave Brawler" .lifelink],
  p "Brave Brawler, there for a while" { field := ["Brave Brawler"] } [.use "Brave Brawler"]
    fun r => [r.pt "Brave Brawler" == some (4, 3), tappedLands r == 5],
  never <| p "Brave Brawler only once" { field := ["Brave Brawler"] } [.use "Brave Brawler", .resolve, .use "Brave Brawler"]
    fun r => [r.pt "Brave Brawler" == some (4, 3)],
  p "Captain America, Super-Soldier" { field := ["Agent of Atlas", "Bear Cub"], hand := ["Captain America, Super-Soldier"] }
    [.cast "Captain America, Super-Soldier"]
    fun r => [r.counters "Captain America, Super-Soldier" .shield == 1, r.has "Agent of Atlas" .hexproof, !r.has "Bear Cub" .hexproof,
      !r.has "Captain America, Super-Soldier" .hexproof, r.has "Captain America, Super-Soldier" .firstStrike],
  never <| p "Captain America, Super-Soldier protects you" { field := ["Captain America, Super-Soldier"], theirHand := ["Burst Lightning"] } []
    (fun r => [r.life 0 == 20, r.life 1 == 18, onField r "Captain America, Super-Soldier" == 1])
    [main, .cast "Burst Lightning", .no, .pick ["player 0"]] (withCounters "Captain America, Super-Soldier" .shield 1),
  p "Captain America, Super-Soldier without the shield" { field := ["Captain America, Super-Soldier", "Agent of Atlas"], theirHand := ["Burst Lightning", "Burst Lightning"] } []
    (fun r => [r.life 0 == 18, !r.has "Agent of Atlas" .hexproof])
    [main, .cast "Burst Lightning", .no, .pick ["Captain America, Super-Soldier"], .resolve, .cast "Burst Lightning", .no, .pick ["player 0"]]
    (withCounters "Captain America, Super-Soldier" .shield 1),
  p "Captain America, Wings of Freedom" { field := ["Captain America, Wings of Freedom", "Agent of Atlas", "Bear Cub"] }
    [.attack ["Captain America, Wings of Freedom", "Agent of Atlas"], .wait .endCombat]
    fun r => [r.pt "Agent of Atlas" == some (3, 3), r.pt "Bear Cub" == some (2, 2), r.pt "Captain America, Wings of Freedom" == some (3, 1), r.life 1 == 14],
  p "Captain America, Wings of Freedom, with more toughness" { field := ["Captain America, Wings of Freedom", "Agent of Atlas"], hand := ["Giant Growth"] }
    [.cast "Giant Growth", .pick ["Captain America, Wings of Freedom"], .resolve, .attack ["Captain America, Wings of Freedom"], .wait .endCombat]
    fun r => [r.pt "Agent of Atlas" == some (7, 7), r.life 1 == 14],
  p "Captain America, Wings of Freedom, ward" { field := ["Captain America, Wings of Freedom"], theirHand := ["Stab"] } []
    (fun r => [onField r "Captain America, Wings of Freedom" == 1, yard r "Stab" == 1]) [.cast "Stab", .pick ["Captain America, Wings of Freedom"], .no],
  p "Captain Marvel, Earth's Protector" { hand := ["Captain Marvel, Earth's Protector"] }
    (theirMain ++ [.cast "Captain Marvel, Earth's Protector", .resolve, .use "Captain Marvel, Earth's Protector"])
    fun r => [r.pt "Captain Marvel, Earth's Protector" == some (6, 5), r.has "Captain Marvel, Earth's Protector" .indestructible, r.game.turn == 6, tappedLands r == 7],
  p "Captain Mar-Vell, Space-Born" { field := ["Captain Mar-Vell, Space-Born"], hand := ["Bear Cub"], theirHand := ["Opt"] }
    (theirLate ++ [.cast "Bear Cub"]) (fun r => [onField r "Bear Cub" == 1, r.game.turn == 6]) [main, .cast "Opt"],
  p "Captain Mar-Vell without a spell" { field := ["Captain Mar-Vell, Space-Born"], hand := ["Bear Cub"], theirHand := ["Opt"] }
    (theirLate ++ [.cast "Bear Cub"]) (fun r => [onField r "Bear Cub" == 1, r.game.turn == 7])]

private def white2 : List Test := [
  p "Colleen Wing, Street Samurai" { field := ["Colleen Wing, Street Samurai", "Bear Cub"], hand := ["Giant Growth"], library := ["Forest", "Opt"] }
    [.cast "Giant Growth", .pick ["Bear Cub"], .pick ["Forest"]]
    fun r => [r.pt "Colleen Wing, Street Samurai" == some (3, 3), onTop r 1 == ["Opt"], r.pt "Bear Cub" == some (5, 5)],
  p "Colleen Wing and a target of the other player" { field := ["Colleen Wing, Street Samurai"], hand := ["Stab"], theirs := ["Serra Angel"] }
    [.cast "Stab", .pick ["Serra Angel"]] fun r => [r.pt "Colleen Wing, Street Samurai" == some (2, 2), r.pt "Serra Angel" == some (2, 2)],
  p "Crowd of True Believers" { field := ["Crowd of True Believers", "Bear Cub"] }
    [.attack ["Bear Cub"], .wait .declareAttackers, .use "Crowd of True Believers", .pick ["Bear Cub"], .wait .endCombat]
    fun r => [r.life 1 == 17, r.life 0 == 21],
  never <| p "Crowd of True Believers and two attackers" { field := ["Crowd of True Believers", "Bear Cub", "Savannah Lions"] }
    [.attack ["Bear Cub", "Savannah Lions"], .wait .declareAttackers, .use "Crowd of True Believers"] fun r => [r.life 0 == 20],
  p "Helicarrier Strike" { hand := ["Helicarrier Strike"], theirs := ["Serra Angel"] }
    [.wait .endStep, .wait .declareAttackers, .cast "Helicarrier Strike", .pick ["Serra Angel"], .wait .endCombat]
    (fun r => [damageOn r "Serra Angel" == [2], r.life 0 == 16]) [main, .attack ["Serra Angel"]],
  p "Helicarrier Strike with teamwork" { field := ["Agent Maria Hill"], hand := ["Helicarrier Strike"], theirs := ["Serra Angel"] }
    [.wait .endStep, .wait .declareAttackers, .cast "Helicarrier Strike", .yes, .pick ["Serra Angel"], .pick ["Agent Maria Hill"], .wait .endCombat]
    (fun r => [yard r "Serra Angel" == 1, r.life 0 == 20, r.pt "Agent Maria Hill" == some (3, 2)]) [main, .attack ["Serra Angel"]],
  p "Helicarrier Strike on a blocker" { field := ["Bear Cub"], hand := ["Helicarrier Strike"], theirs := ["Druid of the Cowl"] }
    [.attack ["Bear Cub"], .wait .declareBlockers, .cast "Helicarrier Strike", .pick ["Druid of the Cowl"], .wait .endCombat]
    (fun r => [yard r "Druid of the Cowl" == 1, onField r "Bear Cub" == 1]) [.block [("Druid of the Cowl", "Bear Cub")]],
  p "Hero in Training" { hand := ["Hero in Training"] } [.cast "Hero in Training"] fun r => [r.handSize 0 == 1, r.life 0 == 20],
  p "Hero in Training next to a Hero" { field := ["Agent of Atlas"], hand := ["Hero in Training"] } [.cast "Hero in Training"] fun r => [r.handSize 0 == 1, r.life 0 == 22],
  p "Invisible Woman, Sue Storm" { field := ["Invisible Woman, Sue Storm", "Agent of Atlas", "Agent 13, Sharon Carter", "Agent Phil Coulson"] }
    [.use "Agent Phil Coulson", .yes]
    fun r => [onField r "Wall" == 1, r.pt "Wall" == some (0, 4), r.has "Wall" .defender, r.pt "Agent of Atlas" == some (3, 3), r.pt "Invisible Woman, Sue Storm" == some (3, 6)],
  never <| p "Invisible Woman, a counter on itself" { field := ["Invisible Woman, Sue Storm", "Bear Cub"], hand := ["Take Up the Shield", "Snakeskin Veil"] }
    [.cast "Take Up the Shield", .pick ["Invisible Woman, Sue Storm"], .resolve, .cast "Snakeskin Veil", .pick ["Bear Cub"], .resolve, .yes]
    fun r => [onField r "Wall" == 0, r.counters "Bear Cub" .p1p1 == 1],
  p "Jennifer Walters" { field := ["Jennifer Walters"], theirHand := ["Opt"] } [.wait .endStep] (fun r => [r.game.turn == 6, yard r "Opt" == 1]) [.cast "Opt"],
  p "Jennifer Walters transforms" { field := ["Jennifer Walters"] } [.use "Jennifer Walters"]
    fun r => [r.pt "The Sensational She-Hulk" == some (6, 6), r.has "The Sensational She-Hulk" .reach, r.has "The Sensational She-Hulk" .trample, tappedLands r == 6],
  p "The Sensational She-Hulk cast" { hand := ["Jennifer Walters"] } [.cast "Jennifer Walters" 1]
    fun r => [onField r "The Sensational She-Hulk" == 1, tappedLands r == 6],
  p "The Sensational She-Hulk and other players' spells" { field := ["Jennifer Walters"], theirHand := ["Opt"] } [.wait .endStep]
    (fun r => [r.game.turn == 6, yard r "Opt" == 1, onField r "The Sensational She-Hulk" == 1]) [.cast "Opt"] (turned "Jennifer Walters"),
  p "The Sensational She-Hulk, damage" { field := ["Jennifer Walters", "Serra Angel"], hand := ["Scorching Dragonfire", "Burst Lightning"] }
    [.cast "Burst Lightning", .no, .pick ["Serra Angel"], .pick ["player 1"], .yes, .resolve, .cast "Scorching Dragonfire", .pick ["The Sensational She-Hulk"]]
    (fun r => [r.life 1 == 18, damageOn r "The Sensational She-Hulk" == [3]]) (fix := turned "Jennifer Walters"),
  p "The Sensational She-Hulk, waiting for more" { field := ["Jennifer Walters", "Serra Angel"], hand := ["Scorching Dragonfire", "Burst Lightning"] }
    [.cast "Burst Lightning", .no, .pick ["Serra Angel"], .pick ["player 1"], .no, .resolve, .cast "Scorching Dragonfire", .pick ["The Sensational She-Hulk"], .pick ["player 1"], .yes]
    (fun r => [r.life 1 == 17]) (fix := turned "Jennifer Walters"),
  p "Kree Commandos" { field := ["Kree Commandos"], hand := ["Opt"], theirs := ["Bear Cub"] }
    [.attack ["Kree Commandos"], .wait .declareAttackers, .cast "Opt", .wait .endCombat] fun r => [r.life 1 == 17, !r.tapped "Kree Commandos", !canBlock r "Bear Cub" "Kree Commandos"],
  p "Luke Cage, Power Man" { field := ["Luke Cage, Power Man"] } [.attack ["Luke Cage, Power Man"], .wait .endCombat] fun r => [r.life 1 == 16, r.has "Luke Cage, Power Man" .indestructible],
  p "Luke Cage and another attacker" { field := ["Luke Cage, Power Man", "Bear Cub"] } [.attack ["Luke Cage, Power Man", "Bear Cub"], .wait .endCombat]
    fun r => [r.life 1 == 16, !r.has "Luke Cage, Power Man" .indestructible],
  p "The Mind Stone" { field := ["The Mind Stone", "Helpful Hunter"] } [.use "The Mind Stone", .wait .endStep, .pick ["Helpful Hunter"], .wait .upkeep]
    fun r => [r.handSize 0 == 1, onField r "Helpful Hunter" == 1, tappedLands r == 6, r.has "The Mind Stone" .indestructible],
  p "The Mind Stone, not harnessed" { field := ["The Mind Stone", "Helpful Hunter"], hand := ["Savannah Lions"], noLands := true } [.cast "Savannah Lions", .wait .endStep, .wait .upkeep]
    fun r => [r.handSize 0 == 0, onField r "Savannah Lions" == 1],
  p "Mockingbird, Ace Agent" { field := ["Mockingbird, Ace Agent"], hand := ["Giant Growth"] }
    [.attack ["Mockingbird, Ace Agent"], .wait .declareAttackers, .cast "Giant Growth", .pick ["Mockingbird, Ace Agent"], .wait .endCombat]
    fun r => [r.life 1 == 8, r.counters "Mockingbird, Ace Agent" .p1p1 == 1],
  p "Monica Rambeau" { field := ["Monica Rambeau"], hand := ["Opt"] } [.cast "Opt", .resolve, .use "Monica Rambeau"]
    fun r => [onField r "Photon, Living Light" == 1, r.pt "Photon, Living Light" == some (5, 5), r.has "Photon, Living Light" .hexproof, r.has "Photon, Living Light" .flying],
  p "Photon, Living Light cast" { field := ["Bear Cub", "Savannah Lions"], hand := ["Monica Rambeau", "Opt"], theirs := ["Serra Angel"] }
    [.cast "Monica Rambeau" 1, .resolve, .cast "Opt"]
    fun r => [r.pt "Bear Cub" == some (3, 3), r.pt "Savannah Lions" == some (3, 2), r.pt "Photon, Living Light" == some (5, 5), r.pt "Serra Angel" == some (4, 4)],
  p "Murdock's Crusade, a creature" { hand := ["Murdock's Crusade"], theirs := ["Serra Angel", "Felidar Retreat"] }
    [.cast "Murdock's Crusade", .pick ["mode 0"], .pick ["Serra Angel"]] fun r => [exiled r "Serra Angel" == 1, onField r "Felidar Retreat" == 1],
  p "Murdock's Crusade, an enchantment" { hand := ["Murdock's Crusade"], theirs := ["Bear Cub", "Felidar Retreat"] }
    [.cast "Murdock's Crusade", .pick ["mode 1"], .pick ["Felidar Retreat"]] fun r => [exiled r "Felidar Retreat" == 1, onField r "Bear Cub" == 1],
  p "Murdock's Crusade with teamwork" { field := ["Bear Cub", "Agent of Atlas"], hand := ["Murdock's Crusade"], theirs := ["Serra Angel", "Felidar Retreat"] }
    [.cast "Murdock's Crusade", .yes, .pick ["mode 0", "mode 1"], .pick ["Serra Angel"], .pick ["Felidar Retreat"], .pick ["Bear Cub", "Agent of Atlas"]]
    fun r => [exiled r "Serra Angel" == 1, exiled r "Felidar Retreat" == 1, r.tapped "Bear Cub", r.tapped "Agent of Atlas"],
  never <| p "Murdock's Crusade, too small" { hand := ["Murdock's Crusade"], theirs := ["Bear Cub", "Pacifism"] } [.cast "Murdock's Crusade"]
    fun r => [inHand r "Murdock's Crusade" == 1]]

private def white3 : List Test := [
  p "Nick Fury, Agent of S.H.I.E.L.D." { field := ["Nick Fury, Agent of S.H.I.E.L.D."], library := ["Bear Cub", "Forest", "Monica Rambeau", "Opt"] }
    [.use "Nick Fury, Agent of S.H.I.E.L.D.", .pick ["Monica Rambeau"], .yes]
    fun r => [r.pt "Nick Fury, Agent of S.H.I.E.L.D." == some (4, 3), onField r "Photon, Living Light" == 1, inLibrary r "Bear Cub" == 1, tappedLands r == 5],
  p "Nick Fury, new, and an Equipment" { hand := ["Nick Fury, Agent of S.H.I.E.L.D."], library := ["Bear Cub", "S.H.I.E.L.D. Spy Kit"] }
    [.cast "Nick Fury, Agent of S.H.I.E.L.D.", .resolve, .use "Nick Fury, Agent of S.H.I.E.L.D.", .pick ["S.H.I.E.L.D. Spy Kit"], .no]
    fun r => [onField r "S.H.I.E.L.D. Spy Kit" == 1, tappedLands r == 5],
  p "Night Nurse, Healer of Heroes" { field := ["Bear Cub"], hand := ["Stab", "Night Nurse, Healer of Heroes"], yard := ["Savannah Lions"] }
    [.cast "Stab", .pick ["Bear Cub"], .resolve, .cast "Night Nurse, Healer of Heroes", .pick ["Bear Cub"]]
    fun r => [inHand r "Bear Cub" == 1, r.has "Night Nurse, Healer of Heroes" .lifelink],
  p "Night Nurse and an old card" { hand := ["Night Nurse, Healer of Heroes"], yard := ["Savannah Lions"] } [.cast "Night Nurse, Healer of Heroes"]
    fun r => [yard r "Savannah Lions" == 1],
  p "Okoye, Dora Milaje Leader" { hand := ["Okoye, Dora Milaje Leader"] } ([.cast "Okoye, Dora Milaje Leader"] ++ nextMain ++ [.attack ["Soldier", "Soldier"], .wait .declareAttackers])
    fun r => [onField r "Soldier" == 2, r.pt "Soldier" == some (1, 1), r.has "Soldier" .firstStrike],
  p "Okoye and those that don't attack" { hand := ["Okoye, Dora Milaje Leader"] } ([.cast "Okoye, Dora Milaje Leader"] ++ nextMain ++ [.attack ["Okoye, Dora Milaje Leader"], .wait .declareAttackers])
    fun r => [!r.has "Soldier" .firstStrike, !r.has "Okoye, Dora Milaje Leader" .firstStrike],
  p "Origin of the Avengers" { hand := ["Origin of the Avengers", "Agent of Atlas"], library := ["Forest", "Opt", "Island", "Swamp"] }
    ([.cast "Origin of the Avengers", .pick ["Forest", "Opt"]] ++ nextMain ++ [.yes, .pick ["Agent of Atlas"]] ++ nextMain)
    fun r => [r.pt "Agent of Atlas" == some (3, 3), inHand r "Island" == 1, inHand r "Swamp" == 1, r.handSize 0 == 2, yard r "Origin of the Avengers" == 1],
  p "Origin of the Avengers without a Hero" { hand := ["Origin of the Avengers", "Luke Cage, Power Man", "Bear Cub"] } ([.cast "Origin of the Avengers"] ++ nextMain ++ [.no])
    fun r => [r.handSize 0 == 4, onField r "Luke Cage, Power Man" == 0],
  p "Panther Pounce" { field := ["Bear Cub"], hand := ["Panther Pounce"] } [.cast "Panther Pounce", .pick ["player 1"], .pick ["Bear Cub"]]
    (fun r => [fieldOf r "Clue" 1 == 1, r.pt "Bear Cub" == some (3, 2), r.has "Bear Cub" .flying, !r.tapped "Bear Cub"]) (fix := tappedAtFirst "Bear Cub"),
  p "Patriot, Shield Wielder" { field := ["Patriot, Shield Wielder", "Bear Cub"] } [.use "Patriot, Shield Wielder", .pick ["Bear Cub"]]
    fun r => [r.pt "Bear Cub" == some (4, 2), r.has "Bear Cub" .hexproof, r.tapped "Patriot, Shield Wielder"],
  p "Political Triumph" { field := ["Political Triumph", "Bear Cub"], hand := ["Release the Dogs"] } [.cast "Release the Dogs"]
    fun r => [yard r "Political Triumph" == 1, r.handSize 0 == 1, r.pt "Bear Cub" == some (3, 3), r.pt "Dog" == some (2, 2)],
  p "Political Triumph, the third counter" { field := ["Political Triumph"], hand := ["Bear Cub"], library := ["Forest", "Opt"] } [.cast "Bear Cub", .pick ["Forest"]]
    (fun r => [r.counters "Political Triumph" (.named "plan") == 3, onTop r 1 == ["Opt"], r.pt "Bear Cub" == some (2, 2)]) (fix := withCounters "Political Triumph" (.named "plan") 2),
  p "Quake, Agent of S.H.I.E.L.D." { field := ["Quake, Agent of S.H.I.E.L.D."], hand := ["Opt"], theirs := ["Serra Angel"] } [.cast "Opt", .pick ["Serra Angel"]]
    fun r => [r.tapped "Serra Angel"],
  p "Quake taps a land" { field := ["Quake, Agent of S.H.I.E.L.D."], hand := ["Opt"], theirs := ["Cryptic Caves"] } [.cast "Opt", .pick ["Cryptic Caves"]]
    fun r => [r.tapped "Cryptic Caves"],
  p "Raft Security Officer, a small creature" { field := ["Raft Security Officer"], theirs := ["Bear Cub", "Serra Angel"] } [.use "Raft Security Officer", .pick ["Bear Cub"]]
    fun r => [r.tapped "Bear Cub", tappedLands r == 1],
  p "Raft Security Officer, a large creature" { field := ["Raft Security Officer"], theirs := ["Bear Cub", "Serra Angel"] } [.use "Raft Security Officer", .pick ["Serra Angel"]]
    fun r => [r.tapped "Serra Angel", tappedLands r == 2],
  p "Red Guardian, Super-Soldier" { hand := ["Red Guardian, Super-Soldier"], theirs := ["Serra Angel", "Bear Cub"] }
    (theirLate ++ [.cast "Red Guardian, Super-Soldier", .pick ["Serra Angel"]]) (fun r => [yard r "Serra Angel" == 1, onField r "Bear Cub" == 1]) [main, .attack ["Serra Angel"]],
  p "Red Guardian without damage" { hand := ["Red Guardian, Super-Soldier"], theirs := ["Serra Angel", "Bear Cub"] } [.cast "Red Guardian, Super-Soldier"]
    fun r => [onField r "Serra Angel" == 1, onField r "Bear Cub" == 1],
  p "The Sentry, Golden Guardian" { hand := ["The Sentry, Golden Guardian"] } ([.cast "The Sentry, Golden Guardian", .pick ["player 1"]] ++ theirLate)
    fun r => [fieldOf r "The Void" 1 == 1, r.pt "The Void" == some (5, 5), r.life 0 == 15, r.has "The Void" .indestructible],
  p "S.H.I.E.L.D. Spy Kit" { field := ["S.H.I.E.L.D. Spy Kit", "Bear Cub"], library := ["Forest", "Opt"] }
    [.use "S.H.I.E.L.D. Spy Kit", .pick ["Bear Cub"], .resolve, .attack ["Bear Cub"], .pick ["Forest"], .wait .endCombat]
    fun r => [r.life 1 == 17, !r.tapped "Bear Cub", onTop r 1 == ["Opt"]],
  p "S.H.I.E.L.D. Spy Kit and two attackers" { field := ["S.H.I.E.L.D. Spy Kit", "Bear Cub", "Savannah Lions"] }
    [.use "S.H.I.E.L.D. Spy Kit", .pick ["Bear Cub"], .resolve, .attack ["Bear Cub", "Savannah Lions"], .wait .endCombat] fun r => [r.life 1 == 15, r.tapped "Bear Cub"],
  p "Super Villain Lockup" { hand := ["Super Villain Lockup", "Disenchant"], theirs := ["Serra Angel", "Bear Cub"] }
    [.cast "Super Villain Lockup", .pick ["Serra Angel"]] (fun r => [exiled r "Serra Angel" == 1, onField r "Bear Cub" == 1]) (fix := tappedAtFirst "Serra Angel"),
  p "Super-Soldier Serum" { field := ["Bear Cub", "S.H.I.E.L.D. Spy Kit", "Goldvein Pick"], hand := ["Super-Soldier Serum"] }
    [.cast "Super-Soldier Serum", .pick ["Bear Cub"], .resolve, .attack ["Bear Cub"], .pick ["S.H.I.E.L.D. Spy Kit", "Goldvein Pick"], .wait .endCombat]
    fun r => [r.pt "Bear Cub" == some (6, 6), r.life 1 == 14, r.has "Bear Cub" .firstStrike, r.has "Bear Cub" .vigilance, hasType r "Bear Cub" .soldier, hasType r "Bear Cub" .bear, onField r "Treasure" == 1],
  p "Super-Soldier Serum on a blocker" { field := ["Bear Cub", "Goldvein Pick"], hand := ["Super-Soldier Serum"], theirs := ["Fire Elemental"] }
    [.cast "Super-Soldier Serum", .pick ["Bear Cub"], .wait .endStep, .wait .declareAttackers, .block [("Bear Cub", "Fire Elemental")], .pick ["Goldvein Pick"], .wait .endCombat]
    (fun r => [yard r "Fire Elemental" == 1, r.pt "Bear Cub" == some (5, 5), damageOn r "Bear Cub" == [0]]) [main, .attack ["Fire Elemental"]],
  p "Take Up the Shield" { field := ["Bear Cub"], hand := ["Take Up the Shield"] } [.cast "Take Up the Shield", .pick ["Bear Cub"]]
    fun r => [r.pt "Bear Cub" == some (3, 3), r.has "Bear Cub" .lifelink, r.has "Bear Cub" .indestructible],
  p "Wakandan Drone Flock" { hand := ["Wakandan Drone Flock"], library := ["Forest", "Island", "Opt"] } [.cast "Wakandan Drone Flock", .pick ["Forest", "Island"]]
    fun r => [onTop r 1 == ["Opt"], r.has "Wakandan Drone Flock" .flying],
  p "Web Up" { hand := ["Web Up"], theirs := ["Phyrexian Arena", "Bear Cub"] } [.cast "Web Up", .pick ["Phyrexian Arena"]] fun r => [exiled r "Phyrexian Arena" == 1],
  p "Web Up leaves" { hand := ["Web Up", "Disenchant"], theirs := ["Bear Cub"] } [.cast "Web Up", .pick ["Bear Cub"], .resolve, .cast "Disenchant", .pick ["Web Up"]]
    fun r => [fieldOf r "Bear Cub" 1 == 1, yard r "Web Up" == 1],
  p "White Widow, Free Agent, counters" { field := ["Bear Cub"], hand := ["White Widow, Free Agent"] } [.cast "White Widow, Free Agent", .pick ["mode 0"], .pick ["Bear Cub", "White Widow, Free Agent"]]
    fun r => [r.pt "Bear Cub" == some (3, 3), r.pt "White Widow, Free Agent" == some (3, 4)],
  p "White Widow, Free Agent, a card back" { hand := ["White Widow, Free Agent"], yard := ["Bear Cub", "Goldvein Pick"] } [.cast "White Widow, Free Agent", .pick ["mode 1"], .pick ["Goldvein Pick"]]
    fun r => [inHand r "Goldvein Pick" == 1]]

/-- Awkward cases.  There are no published rulings for this set, so these follow from the rules named. -/
private def rulings : List Test := [
  p "Ruling: teamwork taps a creature that has just arrived" { hand := ["Fire Elemental", "Murdock's Crusade"], theirs := ["Serra Angel", "Robot Domination"] } -- 702.194a, 302.6
    [.cast "Fire Elemental", .resolve, .cast "Murdock's Crusade", .yes, .pick ["mode 0", "mode 1"], .pick ["Serra Angel"], .pick ["Robot Domination"], .pick ["Fire Elemental"]]
    fun r => [exiled r "Serra Angel" == 1, exiled r "Robot Domination" == 1, r.tapped "Fire Elemental"],
  p "Ruling: a creature didn't attack alone when the other one is gone" { field := ["Luke Cage, Power Man", "Bear Cub"], hand := ["Stab"] } -- 506.5, 508.3
    [.attack ["Luke Cage, Power Man", "Bear Cub"], .cast "Stab", .pick ["Bear Cub"], .wait .endCombat] fun r => [r.life 1 == 18, r.pt "Luke Cage, Power Man" == some (2, 5)],
  p "Ruling: a creature attacked alone although another one joins it" { field := ["Agents of S.H.I.E.L.D.", "Grim Reaper, Lethal Legionnaire"], yard := ["Bear Cub"] } -- 508.4
    [.attack ["Grim Reaper, Lethal Legionnaire"], .yes, .pick ["Bear Cub"], .wait .endCombat] fun r => [r.life 1 == 14, r.pt "Grim Reaper, Lethal Legionnaire" == some (4, 5)],
  p "Ruling: a shield counter is used up, and hexproof with it" { field := ["Captain America, Super-Soldier", "Speed, Young Avenger"], theirHand := ["Hero's Downfall", "Stab"] } [] -- 122.1c
    (fun r => [onField r "Captain America, Super-Soldier" == 1, r.counters "Captain America, Super-Soldier" .shield == 0, yard r "Speed, Young Avenger" == 1])
    [.cast "Hero's Downfall", .pick ["Captain America, Super-Soldier"], .resolve, .cast "Stab", .pick ["Speed, Young Avenger"]] (withCounters "Captain America, Super-Soldier" .shield 1),
  p "Ruling: counters on several Heroes at once are one event" { field := ["Invisible Woman, Sue Storm", "Agent Phil Coulson", "Speed, Young Avenger", "Quicksilver, Brash Blur"] } [.use "Agent Phil Coulson", .yes] -- 603.2c
    fun r => [onField r "Wall" == 1, r.pt "Speed, Young Avenger" == some (3, 3), r.pt "Quicksilver, Brash Blur" == some (2, 2)],
  p "Ruling: Web Up is gone before its ability resolves" { hand := ["Web Up", "Disenchant"], theirs := ["Serra Angel"] } [.cast "Web Up", .pick ["Serra Angel"], .cast "Disenchant", .pick ["Web Up"]] -- 610.3b
    fun r => [onField r "Serra Angel" == 1, yard r "Web Up" == 1],
  p "Ruling: one spell with two targets is cast once" { field := ["Colleen Wing, Street Samurai", "Bear Cub"], hand := ["Epic Fight"], theirs := ["Savannah Lions"] } -- 603.2
    [.cast "Epic Fight", .pick ["mode 0", "mode 1"], .pick ["Colleen Wing, Street Samurai"], .pick ["Bear Cub"], .pick ["Savannah Lions"]]
    fun r => [r.counters "Colleen Wing, Street Samurai" .p1p1 == 1, r.pt "Colleen Wing, Street Samurai" == some (6, 6)],
  p "Ruling: Political Triumph and two creatures at once" { field := ["Political Triumph"], hand := ["Borough Backup"] } [.cast "Borough Backup"] -- 122.7, 603.3
    (fun r => [yard r "Political Triumph" == 1, r.handSize 0 == 1, pts r "Hero" == [(4, 3), (4, 3)]]) (fix := withCounters "Political Triumph" (.named "plan") 3)]

def white : List Test := white1 ++ white2 ++ white3 ++ rulings

end MTG.Test.MSH
