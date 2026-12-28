import MTG.Test.HOB.Common

/-! # Scenarios for The Hobbit: black cards -/

namespace MTG.Test.HOB
open MTG.Cards

private def first : List Test := [
  p "Along the Crooked Way" { hand := ["Along the Crooked Way"], yard := ["Bear Cub", "Opt"] } [.cast "Along the Crooked Way", .pick ["Bear Cub"], .resolve, .use "Along the Crooked Way"]
    fun r => [inHand r "Bear Cub" == 1, r.pt "Goblin Army" == some (1, 1), r.has "Goblin Army" .menace],
  p "Along the Crooked Way counts creature cards of yours" { field := ["Along the Crooked Way"], hand := ["Angel of Finality"], yard := ["Opt", "Forest"], theirYard := ["Bear Cub"] }
    [.cast "Angel of Finality", .pick ["player 1"], .resolve] fun r => [exiled r "Bear Cub" == 1, onField r "Goblin Army" == 0],
  p "Azog, Moria's Ruin" { hand := ["Azog, Moria's Ruin"], theirs := ["Serra Angel"] } [.cast "Azog, Moria's Ruin", .pick ["Serra Angel"]]
    fun r => [yard r "Serra Angel" == 1, theirs r "Goblin Army" == 1, r.pt "Goblin Army" == some (4, 4), r.handSize 0 == 0],
  p "Azog and a creature of yours" { field := ["Bear Cub"], hand := ["Azog, Moria's Ruin"] } [.cast "Azog, Moria's Ruin", .pick ["Bear Cub"]]
    fun r => [yours r "Goblin Army" == 1, r.pt "Goblin Army" == some (2, 2), r.handSize 0 == 1],
  p "Azog alone" { hand := ["Azog, Moria's Ruin"], theirs := ["Bear Cub"] } [.cast "Azog, Moria's Ruin", .pick []] fun r => [onField r "Bear Cub" == 1, onField r "Goblin Army" == 0, r.handSize 0 == 0],
  p "Bilbo's Deadly Slice" { hand := ["Bilbo's Deadly Slice"], theirs := ["Serra Angel"] } [.cast "Bilbo's Deadly Slice", .pick ["Serra Angel"]] fun r => [yard r "Serra Angel" == 1],
  p "Crude Bent Blade" { field := ["Savannah Lions"], hand := ["Crude Bent Blade"], theirs := ["Bear Cub", "Serra Angel"] }
    [.cast "Crude Bent Blade", .pick ["player 1"], .resolve, .use "Crude Bent Blade", .pick ["Savannah Lions"]]
    (fun r => [yard r "Bear Cub" == 1, onField r "Serra Angel" == 1, r.pt "Savannah Lions" == some (4, 2)]) [.pick ["Bear Cub"]],
  p "Desolation Prowler" { field := ["Desolation Prowler"] } [.use "Desolation Prowler"] fun r => [r.life 0 == 18, r.pt "Desolation Prowler" == some (4, 4)],
  p "Desolation Prowler, once each turn" { field := ["Desolation Prowler"] } [.use "Desolation Prowler", .resolve, .use "Desolation Prowler"]
    fun r => [r.life 0 == 16, r.game.turn == 6, r.pt "Desolation Prowler" == some (4, 4)],
  p "Down, Down to Goblin-town I" { hand := ["Down, Down to Goblin-town"], theirHand := ["Forest", "Opt", "Bear Cub"] } [.cast "Down, Down to Goblin-town", .pick ["player 1"], .pick ["Forest", "Bear Cub"]]
    fun r => [yard r "Bear Cub" == 1, r.handSize 1 == 2],
  p "Down, Down to Goblin-town II" { field := ["Down, Down to Goblin-town"] } (nextMain ++ [.resolve]) (fun r => [r.pt "Goblin Army" == some (1, 1)]) (fix := withCounters "Down, Down to Goblin-town" .lore 1),
  p "Down, Down to Goblin-town III and IV" { field := ["Down, Down to Goblin-town"] } (nextMain ++ [.pick ["player 1"], .resolve] ++ nextMain ++ [.pick ["player 1"]])
    (fun r => [r.life 0 == 22, r.life 1 == 18, yard r "Down, Down to Goblin-town" == 1]) (fix := withCounters "Down, Down to Goblin-town" .lore 2),
  p "Dreaded Bat-Cloud" { hand := ["Stab", "Dreaded Bat-Cloud"], theirs := ["Bear Cub"] } [.cast "Stab", .pick ["Bear Cub"], .resolve, .cast "Dreaded Bat-Cloud"]
    fun r => [tappedLands r == 3, r.has "Dreaded Bat-Cloud" .flying, r.has "Dreaded Bat-Cloud" .deathtouch],
  p "Dreaded Bat-Cloud at full price" { hand := ["Dreaded Bat-Cloud"] } [.cast "Dreaded Bat-Cloud"] fun r => [tappedLands r == 5],
  p "Front Porch Sentries" { field := ["Front Porch Sentries"], hand := ["Stab"], theirs := ["Savannah Lions", "Bear Cub"] } [.cast "Stab", .pick ["Front Porch Sentries"], .pick ["Savannah Lions"]]
    fun r => [yard r "Savannah Lions" == 1, r.pt "Bear Cub" == some (2, 2)],
  p "Gathering of Darkness" { hand := ["Gathering of Darkness"], yard := ["Bear Cub"] } [.cast "Gathering of Darkness", .pick ["Bear Cub"]] fun r => [inHand r "Bear Cub" == 1, r.pt "Goblin Army" == some (3, 3)],
  p "Gathering of Darkness without a target" { hand := ["Gathering of Darkness"], yard := ["Bear Cub"] } [.cast "Gathering of Darkness", .pick []] fun r => [yard r "Bear Cub" == 1, r.pt "Goblin Army" == some (3, 3)],
  p "Gnashing of Teeth, one creature" { hand := ["Gnashing of Teeth"], theirs := ["Serra Angel", "Savannah Lions"] } [.cast "Gnashing of Teeth", .pick ["mode 0"], .pick ["Serra Angel"]]
    fun r => [exiled r "Serra Angel" == 1, yard r "Serra Angel" == 0, onField r "Savannah Lions" == 1],
  p "Gnashing of Teeth, all creatures" { field := ["Savannah Lions"], hand := ["Gnashing of Teeth"], theirs := ["Serra Angel", "Savannah Lions"] } [.cast "Gnashing of Teeth", .pick ["mode 1"], .pick ["player 1"]]
    fun r => [r.pt "Serra Angel" == some (3, 3), yardOf r "Savannah Lions" 1 == 1, yours r "Savannah Lions" == 1]]

private def second : List Test := [
  p "Gollum, Riddle Master" { field := ["Bear Cub"], hand := ["Gollum, Riddle Master"], theirHand := ["Opt", "Think Twice", "Boltwave", "Unsummon"] }
    [.cast "Gollum, Riddle Master", .pick ["odd"], .wait .endStep, .wait .upkeep, .pick ["mode 2"], .pick ["mode 0"], .pick ["mode 1"], .wait .endCombat]
    (fun r => [r.handSize 0 == 2, r.pt "Gollum, Riddle Master" == some (4, 2), r.life 1 == 18, r.life 0 == 19])
    [.wait .main1 true, .cast "Opt", .resolve, .cast "Think Twice", .resolve, .cast "Boltwave", .resolve, .cast "Unsummon", .pick ["Bear Cub"]],
  p "Gollum, Riddle Master, even" { hand := ["Gollum, Riddle Master"], theirHand := ["Opt", "Think Twice"] } [.cast "Gollum, Riddle Master", .pick ["even"], .wait .endStep, .wait .upkeep, .pick ["mode 0"]]
    (fun r => [r.pt "Gollum, Riddle Master" == some (4, 2), r.life 1 == 20]) [.wait .main1 true, .cast "Opt", .resolve, .cast "Think Twice"],
  p "Gollum, Silent Slinker" { field := ["Gollum, Silent Slinker"] } [] fun r => [r.has "Gollum, Silent Slinker" .menace, r.pt "Gollum, Silent Slinker" == some (4, 3)],
  p "Meager Meal" { field := ["Bear Cub"], hand := ["Gollum, Silent Slinker"] } [.cast "Gollum, Silent Slinker" 1, .pick ["Bear Cub"], .pick ["player 0"], .resolve]
    fun r => [r.pt "Bear Cub" == some (3, 3), r.life 0 == 22, away r "Meager Meal"],
  p "Meager Meal, life only" { field := ["Bear Cub"], hand := ["Gollum, Silent Slinker"] } [.cast "Gollum, Silent Slinker" 1, .pick [], .pick ["player 1"], .resolve] fun r => [r.pt "Bear Cub" == some (2, 2), r.life 1 == 22],
  p "Gollum the Abandoned" { hand := ["Gollum the Abandoned"], yard := ["Bear Cub"], theirYard := ["Opt"], theirs := ["Savannah Lions"] } [.cast "Gollum the Abandoned", .pick ["Bear Cub", "Opt"]]
    fun r => [exiled r "Opt" == 1, yard r "Bear Cub" == 1, r.life 1 == 18, !canBlock r "Gollum the Abandoned" "Savannah Lions"],
  p "Gollum the Abandoned comes back" { field := ["Bear Cub", "Key to the Side-Door"], yard := ["Gollum the Abandoned"] } [.use "Gollum the Abandoned", .pick ["Bear Cub"]]
    fun r => [inHand r "Gollum the Abandoned" == 1, yard r "Bear Cub" == 1, tappedLands r == 2],
  p "Great Fierce Bee" { field := ["Great Fierce Bee", "Savannah Lions"], hand := ["Stab"], library := ["Forest", "Opt"] } [.cast "Stab", .pick ["Savannah Lions"], .pick ["Forest"]]
    fun r => [onTop r 1 == ["Opt"], inLibrary r "Forest" == 1, r.has "Great Fierce Bee" .flying],
  p "Great Fierce Bee and two deaths" { field := ["Great Fierce Bee", "Savannah Lions", "Healer's Hawk"], hand := ["Seismic Rupture"], library := ["Forest", "Mountain", "Opt"] }
    [.cast "Seismic Rupture", .pick ["Forest"]] fun r => [onTop r 1 == ["Mountain"], yard r "Savannah Lions" == 1, onField r "Great Fierce Bee" == 1],
  p "Great Ugly-Looking Goblin" { field := ["Great Ugly-Looking Goblin", "Bear Cub", "Savannah Lions"], theirs := ["Bear Cub"] } []
    (fun r => [r.has "Bear Cub" .menace, !r.has "Savannah Lions" .menace, !r.has "Great Ugly-Looking Goblin" .menace]) (fix := withCounters "Bear Cub" .p1p1 1),
  p "Clap! Snap!, then the Goblin" { hand := ["Great Ugly-Looking Goblin"] } [.cast "Great Ugly-Looking Goblin" 1, .resolve, .cast "Great Ugly-Looking Goblin"]
    fun r => [r.pt "Goblin Army" == some (2, 2), r.has "Goblin Army" .menace, tappedLands r == 8, !away r "Clap! Snap!"],
  p "Head of the Hunt" { field := ["Head of the Hunt", "Savannah Lions"], hand := ["Stab", "Stab"], theirs := ["Bear Cub"] } [.cast "Stab", .pick ["Bear Cub"], .resolve, .cast "Stab", .pick ["Savannah Lions"]]
    fun r => [exiled r "Bear Cub" == 1, yours r "Wolf" == 1, yard r "Savannah Lions" == 1, r.pt "Wolf" == some (2, 2)],
  p "Head of the Hunt has flash" { hand := ["Head of the Hunt"] } [.wait .upkeep, .cast "Head of the Hunt"] fun r => [onField r "Head of the Hunt" == 1, r.game.turn == 6],
  p "Inside Information" { hand := ["Inside Information"], theirLibrary := ["Bear Cub", "Forest", "Opt"] }
    [.cast "Inside Information", .num 2, .pick ["player 1"], .resolve, .cast "Bear Cub", .resolve, .play "Forest"]
    fun r => [yours r "Bear Cub" == 1, r.life 0 == 18, landCount r == 16, tappedLands r == 4, inLibrary r "Opt" == 1],
  p "Inside Information, a turn later" { hand := ["Inside Information"], theirLibrary := ["Bear Cub"] } [.cast "Inside Information", .num 1, .pick ["player 1"], .wait .upkeep true, .cast "Bear Cub"]
    (fun r => [exiled r "Bear Cub" == 1]) |> impossible,
  p "The Master of Lake-town" { field := ["The Master of Lake-town"], hand := ["Boltwave"] } [.cast "Boltwave"] fun r => [r.life 1 == 17, yardSize r 1 == 3, yardSize r 0 == 1, r.has "The Master of Lake-town" .deathtouch],
  p "The Master of Lake-town and your own life" { field := ["The Master of Lake-town", "Desolation Prowler"] } [.use "Desolation Prowler"] fun r => [r.life 0 == 18, yardSize r 0 == 2],
  p "The Master of Lake-town dies" { field := ["The Master of Lake-town"], hand := ["Hero's Downfall"], yard := seven, theirYard := seven.drop 1 } [.cast "Hero's Downfall", .pick ["The Master of Lake-town"]] fun r => [r.handSize 0 == 1],
  p "Nighthowl Pursuer" { field := ["Nighthowl Pursuer", "Serra Angel"] } [.attack ["Nighthowl Pursuer"], .wait .endCombat] fun r => [r.life 1 == 17, r.has "Nighthowl Pursuer" .menace],
  p "Nighthowl Pursuer without strength" { field := ["Nighthowl Pursuer", "Bear Cub"], theirs := ["Serra Angel"] } [.attack ["Nighthowl Pursuer"], .wait .endCombat] fun r => [r.life 1 == 19],
  p "Rage into the Valley" { hand := ["Rage into the Valley"] } [.cast "Rage into the Valley"] fun r => [r.handSize 0 == 1, r.life 0 == 19, r.pt "Goblin Army" == some (2, 2)]]

private def third : List Test := [
  p "Ravening Warg" { field := ["Ravening Warg", "Serra Angel"] } [.attack ["Ravening Warg"], .wait .endCombat] fun r => [r.life 0 == 22, r.has "Ravening Warg" .deathtouch],
  p "Ravening Warg without strength" { field := ["Ravening Warg"] } [.attack ["Ravening Warg"], .wait .endCombat] fun r => [r.life 0 == 20, r.life 1 == 18],
  p "Reverent Howl, cards" { hand := ["Reverent Howl"] } [.cast "Reverent Howl", .pick ["mode 0"], .pick ["player 1"]] fun r => [r.handSize 1 == 2, r.life 1 == 18],
  p "Reverent Howl, a creature" { field := ["Bear Cub"], hand := ["Reverent Howl"] } [.cast "Reverent Howl", .pick ["mode 1"], .pick ["Bear Cub"], .resolve, .attack ["Bear Cub"], .wait .endCombat]
    fun r => [r.pt "Bear Cub" == some (4, 4), r.life 0 == 24, r.life 1 == 16],
  p "Rhovanion Rampager" { field := ["Rhovanion Rampager", "Bear Cub"] } [.attack ["Rhovanion Rampager"], .yes, .wait .endCombat] fun r => [r.pt "Rhovanion Rampager" == some (5, 4), yard r "Bear Cub" == 1, r.life 1 == 15],
  p "Rhovanion Rampager, declined" { field := ["Rhovanion Rampager", "Bear Cub"] } [.attack ["Rhovanion Rampager"], .no, .wait .endCombat] fun r => [r.pt "Rhovanion Rampager" == some (3, 2), onField r "Bear Cub" == 1],
  p "Rhovanion Rampager dies" { field := ["Rhovanion Rampager"], hand := ["Bilbo's Deadly Slice"] } [.cast "Bilbo's Deadly Slice", .pick ["Rhovanion Rampager"]] fun r => [r.pt "Goblin Army" == some (3, 3)],
  p "The Sackville-Bagginses" { field := ["Key to the Side-Door", "Bear Cub"], hand := ["The Sackville-Bagginses"] } [.cast "The Sackville-Bagginses", .yes, .pick ["Key to the Side-Door"]]
    fun r => [yard r "Key to the Side-Door" == 1, r.handSize 0 == 1, onField r "Treasure" == 1, r.life 1 == 20],
  p "The Sackville-Bagginses and a token" { field := ["The Sackville-Bagginses", "Snowslope Hunter"], hand := ["Dragon Fodder"] }
    [.cast "Dragon Fodder", .resolve, .use "Snowslope Hunter", .pick ["Goblin"], .pick ["player 1"]] fun r => [r.life 1 == 19, onField r "Goblin" == 1],
  p "The Sackville-Bagginses and a card" { field := ["The Sackville-Bagginses", "Snowslope Hunter", "Bear Cub"] } [.use "Snowslope Hunter", .pick ["Bear Cub"]] fun r => [r.life 1 == 20, yard r "Bear Cub" == 1],
  p "Stir Up Trouble with a sacrifice" { field := ["Savannah Lions"], hand := ["Stir Up Trouble"], theirs := ["Serra Angel"] } [.cast "Stir Up Trouble", .pick ["mode 0"], .pick ["Serra Angel"]]
    fun r => [yard r "Savannah Lions" == 1, yard r "Serra Angel" == 1, tappedLands r == 1],
  p "Stir Up Trouble with mana" { field := ["Savannah Lions"], hand := ["Stir Up Trouble"], theirs := ["Serra Angel"] } [.cast "Stir Up Trouble", .pick ["mode 1"], .pick ["Serra Angel"]] fun r => [yard r "Serra Angel" == 1, tappedLands r == 5],
  p "Stony-Voiced Goblins" { hand := ["Stony-Voiced Goblins", "Forest"], theirHand := ["Opt", "Bear Cub"] } [.cast "Stony-Voiced Goblins"] (fun r => [r.handSize 0 == 1, inHand r "Opt" 1 == 1, yard r "Bear Cub" == 1]) [.pick ["Bear Cub"]],
  p "Supper for Spiders" { hand := ["Stab", "Supper for Spiders"], theirs := ["Bear Cub"], theirYard := ["Serra Angel"] }
    [.cast "Stab", .pick ["Bear Cub"], .resolve, .cast "Supper for Spiders", .resolve, .use "Bear Cub"]
    fun r => [r.life 0 == 23, yardOf r "Bear Cub" 1 == 1, yard r "Serra Angel" == 1, tappedLands r == 5],
  p "Supper for Spiders makes Food" { hand := ["Stab", "Supper for Spiders"], theirs := ["Bear Cub"] } [.cast "Stab", .pick ["Bear Cub"], .resolve, .cast "Supper for Spiders"]
    fun r => [yours r "Bear Cub" == 1, isType r "Bear Cub" .artifact, !isType r "Bear Cub" .creature, !hasType r "Bear Cub" .bear]]

def black : List Test := first ++ second ++ third

end MTG.Test.HOB
