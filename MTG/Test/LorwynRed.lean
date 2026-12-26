import MTG.Test.LorwynBlack

/-! # Scenarios for Lorwyn Eclipsed: red cards -/

namespace MTG.Test
open MTG.Cards

def lorwynRed : List Test := [
  p "Ashling, Rekindled" { hand := ["Ashling, Rekindled", "Stab"], library := ["Opt"] } [.cast "Ashling, Rekindled", .yes]
    fun r => [yard r "Stab" == 1, inHand r "Opt" == 1],
  p "Ashling turns" { field := ["Ashling, Rekindled"], hand := ["Bear Cub", "Serra Angel"] } (nextMain ++ [.yes, .pick ["white"], .cast "Serra Angel"])
    fun r => [onField r "Ashling, Rimebound" == 1, onField r "Serra Angel" == 1, tappedLands r == 4],
  p "Ashling, Rimebound, mana for small spells" { field := ["Ashling, Rekindled"], hand := ["Bear Cub"], noLands := true } (nextMain ++ [.pick ["green"], .cast "Bear Cub"])
    (fun r => [onField r "Bear Cub" == 0]) (fix := turned "Ashling, Rekindled"),
  p "Boldwyr Aggressor" { field := ["Boldwyr Aggressor", "Brambleback Brute"] } [.attack ["Brambleback Brute"], .wait .endCombat] fun r => [r.life 1 == 12],
  p "Boneclub Berserker" { field := ["Boneclub Berserker", "Swab Goblin", "Changeling Wayfinder", "Bear Cub"] } [.resolve] fun r => [r.pt "Boneclub Berserker" == some (6, 4)],
  p "Boulder Dash" { hand := ["Boulder Dash"], theirs := ["Bear Cub"] } [.cast "Boulder Dash", .pick ["Bear Cub"], .pick ["player 1"]] fun r => [yard r "Bear Cub" == 1, r.life 1 == 19],
  p "Brambleback Brute" { field := ["Bear Cub"], hand := ["Brambleback Brute"], theirs := ["Serra Angel"] } [.cast "Brambleback Brute", .resolve, .use "Brambleback Brute", .pick ["Serra Angel"]]
    fun r => [r.pt "Brambleback Brute" == some (3, 4), !canBlock r "Serra Angel" "Bear Cub"],
  p "Burning Curiosity" { field := ["Serra Angel"], hand := ["Burning Curiosity"], library := ["Opt", "Forest", "Bear Cub"] } [.cast "Burning Curiosity", .yes, .resolve, .cast "Bear Cub", .resolve, .play "Forest"]
    fun r => [onField r "Bear Cub" == 1, exiled r "Opt" == 1, landCount r == 16, r.pt "Serra Angel" == some (3, 3)],
  p "Burning Curiosity without blight" { field := ["Serra Angel"], hand := ["Burning Curiosity"], library := ["Opt", "Forest", "Bear Cub"] } [.cast "Burning Curiosity", .no]
    fun r => [exiled r "Opt" == 1, exiled r "Forest" == 1, exiled r "Bear Cub" == 0],
  p "Champion of the Path" { hand := ["Champion of the Path", "Moonshadow", "Flamekin Gildweaver"] } [.cast "Champion of the Path", .pick ["Moonshadow"], .resolve, .cast "Flamekin Gildweaver"]
    fun r => [exiled r "Moonshadow" == 1, r.life 1 == 16],
  p "Cinder Strike" { field := ["Bear Cub"], hand := ["Cinder Strike"], theirs := ["Serra Angel"] } [.cast "Cinder Strike", .yes, .pick ["Serra Angel"]]
    fun r => [yard r "Serra Angel" == 1, r.pt "Bear Cub" == some (1, 1)],
  p "Cinder Strike without blight" { field := ["Bear Cub"], hand := ["Cinder Strike"], theirs := ["Serra Angel"] } [.cast "Cinder Strike", .no, .pick ["Serra Angel"]]
    fun r => [onField r "Serra Angel" == 1, r.pt "Bear Cub" == some (2, 2)],
  p "Collective Inferno" { field := ["Swab Goblin", "Bear Cub"], hand := ["Collective Inferno"] } [.cast "Collective Inferno", .pick ["Goblin"], .resolve, .attack ["Swab Goblin", "Bear Cub"], .wait .endCombat]
    fun r => [r.life 1 == 14],
  p "Elder Auntie" { hand := ["Elder Auntie"] } [.cast "Elder Auntie"] fun r => [r.pt "Goblin" == some (1, 1)],
  p "End-Blaze Epiphany" { hand := ["End-Blaze Epiphany"], library := ["Opt", "Forest", "Stab", "Bear Cub"], theirs := ["Savannah Lions"] }
    [.cast "End-Blaze Epiphany", .num 1, .pick ["Savannah Lions"], .pick ["Forest"], .resolve, .play "Forest"] fun r => [exiled r "Opt" == 1, landCount r == 16, exiled r "Stab" == 0],
  p "Enraged Flamecaster" { field := ["Enraged Flamecaster"], hand := ["Serra Angel", "Bear Cub"] } [.cast "Serra Angel", .resolve, .cast "Bear Cub"] fun r => [r.life 1 == 18],
  p "Explosive Prodigy" { field := ["Bear Cub", "Savannah Lions"], hand := ["Explosive Prodigy"], theirs := ["Serra Angel", "Treetop Snarespinner"] } [.cast "Explosive Prodigy", .pick ["Treetop Snarespinner"]]
    fun r => [(r.named .battlefield "Treetop Snarespinner").all fun o => (r.game.obj o).damage == 3],
  p "Feed the Flames" { hand := ["Feed the Flames"], theirs := ["Serra Angel"] } [.cast "Feed the Flames", .pick ["Serra Angel"]] fun r => [exiled r "Serra Angel" == 1],
  p "Flame-Chain Mauler" { field := ["Flame-Chain Mauler"] } [.use "Flame-Chain Mauler"] fun r => [r.pt "Flame-Chain Mauler" == some (3, 2), r.has "Flame-Chain Mauler" .menace],
  p "Flamebraider" { field := ["Flamebraider", "Mountain", "Island"], hand := ["Flamekin Gildweaver"], noLands := true } [.cast "Flamekin Gildweaver"] fun r => [onField r "Flamekin Gildweaver" == 1],
  p "Flamebraider and another spell" { field := ["Flamebraider", "Forest"], hand := ["Bear Cub"], noLands := true } [.cast "Bear Cub"] fun r => [inHand r "Bear Cub" == 1],
  p "Flamekin Gildweaver" { hand := ["Flamekin Gildweaver"] } [.cast "Flamekin Gildweaver"] fun r => [onField r "Treasure" == 1],
  p "Giantfall fights" { field := ["Serra Angel"], hand := ["Giantfall"], theirs := ["Bear Cub"] } [.cast "Giantfall", .pick ["mode 0"], .pick ["Serra Angel"], .pick ["Bear Cub"]] fun r => [yard r "Bear Cub" == 1],
  p "Giantfall an artifact" { hand := ["Giantfall"], theirs := ["Barbed Bloodletter"] } [.cast "Giantfall", .pick ["Barbed Bloodletter"]] fun r => [yard r "Barbed Bloodletter" == 1],
  p "Goatnap" { hand := ["Goatnap"], theirs := ["Serra Angel"] } [.cast "Goatnap", .pick ["Serra Angel"], .resolve, .attack ["Serra Angel"], .wait .endCombat]
    (fun r => [r.life 1 == 16]) (fix := tappedAtFirst "Serra Angel"),
  p "Goatnap a Goat" { hand := ["Goatnap"], theirs := ["Changeling Wayfinder"] } [.cast "Goatnap", .pick ["Changeling Wayfinder"]] fun r => [r.pt "Changeling Wayfinder" == some (4, 2)],
  p "Goliath Daydreamer" { field := ["Goliath Daydreamer"], hand := ["Opt"] } [.cast "Opt", .resolve, .attack ["Goliath Daydreamer"], .pick ["Opt"], .wait .endCombat]
    fun r => [r.handSize 0 == 2, tappedLands r == 1, exiled r "Opt" == 0, yard r "Opt" == 1],
  p "Goliath Daydreamer and a creature" { field := ["Goliath Daydreamer"], hand := ["Bear Cub", "Opt"] } [.cast "Bear Cub", .resolve, .cast "Opt"] fun r => [onField r "Bear Cub" == 1, exiled r "Opt" == 1],
  p "Gristle Glutton" { field := ["Gristle Glutton"], hand := ["Stab"] } [.use "Gristle Glutton"] fun r => [yard r "Stab" == 1, r.handSize 0 == 1, r.pt "Gristle Glutton" == some (0, 2)],
  p "Gristle Glutton with an empty hand" { field := ["Gristle Glutton"] } [.use "Gristle Glutton"] fun r => [r.handSize 0 == 0],
  p "Hexing Squelcher" { field := ["Hexing Squelcher"], hand := ["Bear Cub"], theirHand := ["Spell Snare"] } [.cast "Bear Cub"] (fun r => [onField r "Bear Cub" == 1, yard r "Spell Snare" == 1])
    [.cast "Spell Snare", .pick ["Bear Cub"]],
  p "Hexing Squelcher wards" { field := ["Hexing Squelcher", "Bear Cub"], theirHand := ["Hero's Downfall"] } [.resolve] (fun r => [r.life 1 == 18, yard r "Bear Cub" == 1])
    [.wait .main1 true, .cast "Hero's Downfall", .pick ["Bear Cub"], .yes],
  p "Impolite Entrance" { field := ["Bear Cub"], hand := ["Impolite Entrance"] } [.cast "Impolite Entrance", .pick ["Bear Cub"]] fun r => [r.has "Bear Cub" .trample, r.has "Bear Cub" .haste, r.handSize 0 == 1],
  p "Kindle the Inner Flame" { field := ["Serra Angel"], hand := ["Kindle the Inner Flame"] } [.cast "Kindle the Inner Flame", .pick ["Serra Angel"], .resolve, .attack ["Serra Angel"], .wait .endCombat, .wait .endStep, .wait .upkeep]
    fun r => [onField r "Serra Angel" == 1, r.life 1 == 16],
  p "Kindle the Inner Flame from the graveyard" { field := ["Serra Angel", "Flamebraider", "Moonshadow"], hand := ["Flamekin Gildweaver"], yard := ["Kindle the Inner Flame"] }
    [.cast "Kindle the Inner Flame", .pick ["Serra Angel"], .pick ["Flamebraider", "Moonshadow", "Flamekin Gildweaver"]] fun r => [onField r "Serra Angel" == 2, exiled r "Kindle the Inner Flame" == 1, tappedLands r == 2],
  p "Kulrath Zealot" { hand := ["Kulrath Zealot"], library := ["Forest"] } [.cast "Kulrath Zealot", .resolve, .play "Forest"] fun r => [landCount r == 16],
  p "Kulrath Zealot cycled" { hand := ["Kulrath Zealot"], library := ["Opt", "Island"] } [.use "Kulrath Zealot", .pick ["Island"]] fun r => [inHand r "Island" == 1],
  p "Lasting Tarfire" { field := ["Lasting Tarfire", "Gristle Glutton"], hand := ["Stab"] } [.use "Gristle Glutton", .wait .endStep, .wait .upkeep] fun r => [r.life 1 == 18],
  p "Lasting Tarfire without counters" { field := ["Lasting Tarfire"] } [.wait .endStep, .wait .upkeep] fun r => [r.life 1 == 20],
  p "Lavaleaper" { field := ["Lavaleaper", "Plains", "Plains", "Plains"], hand := ["Serra Angel"], noLands := true } [.cast "Serra Angel", .resolve, .attack ["Serra Angel"], .wait .endCombat] fun r => [r.life 1 == 16],
  p "Meek Attack" { field := ["Meek Attack"], hand := ["Silvergill Peddler", "Serra Angel"] } [.use "Meek Attack", .pick ["Silvergill Peddler"], .resolve, .attack ["Silvergill Peddler"], .pick ["Wastes"], .wait .endCombat]
    fun r => [r.life 1 == 18, inHand r "Serra Angel" == 1],
  p "Meek Attack, at the end" { field := ["Meek Attack"], hand := ["Bear Cub", "Serra Angel"] } [.use "Meek Attack", .pick ["Bear Cub"], .wait .endStep, .wait .upkeep] fun r => [yard r "Bear Cub" == 1],
  p "Reckless Ransacking" { field := ["Bear Cub"], hand := ["Reckless Ransacking"] } [.cast "Reckless Ransacking", .pick ["Bear Cub"]] fun r => [r.pt "Bear Cub" == some (5, 4), onField r "Treasure" == 1],
  p "Scuzzback Scrounger" { field := ["Scuzzback Scrounger"] } (nextMain ++ [.yes]) fun r => [r.pt "Scuzzback Scrounger" == some (2, 1), onField r "Treasure" == 1],
  p "Sear" { hand := ["Sear"], theirs := ["Serra Angel"] } [.cast "Sear", .pick ["Serra Angel"]] fun r => [yard r "Serra Angel" == 1],
  p "Sizzling Changeling" { field := ["Sizzling Changeling"], hand := ["Hero's Downfall"], library := ["Opt"] } [.cast "Hero's Downfall", .pick ["Sizzling Changeling"], .resolve, .cast "Opt"] fun r => [yard r "Opt" == 1],
  p "Soul Immolation" { field := ["Serra Angel"], hand := ["Soul Immolation"], theirs := ["Bear Cub", "Serra Angel"] } [.cast "Soul Immolation", .num 3]
    fun r => [r.life 1 == 17, yard r "Bear Cub" == 1, r.count .battlefield "Serra Angel" (some 1) == 1, r.pt "Serra Angel" == some (1, 1)],
  p "Soulbright Seeker" { field := ["Moonshadow"], hand := ["Soulbright Seeker"] } [.cast "Soulbright Seeker", .pick ["mode 0"], .pick ["Moonshadow"]] fun r => [tappedLands r == 1, onField r "Soulbright Seeker" == 1],
  p "Soulbright Seeker, the third time" { field := ["Soulbright Seeker", "Forest"], hand := ["Serra Angel", "Shivan Dragon"] }
    ((List.replicate 3 [Say.use "Soulbright Seeker", .pick ["Soulbright Seeker"], .resolve]).flatten ++ [.cast "Shivan Dragon"]) fun r => [r.has "Soulbright Seeker" .trample, onField r "Shivan Dragon" == 1, tappedLands r ≤ 5],
  p "Sourbread Auntie" { hand := ["Sourbread Auntie"] } [.cast "Sourbread Auntie", .yes] fun r => [r.pt "Sourbread Auntie" == some (2, 1), onField r "Goblin" == 2],
  p "Spinerock Tyrant" { field := ["Spinerock Tyrant"], hand := ["Cinder Strike"], theirs := ["Serra Angel", "Shivan Dragon"] }
    [.cast "Cinder Strike", .no, .pick ["Serra Angel"], .yes, .pick ["Shivan Dragon"]] fun r => [r.pt "Serra Angel" == some (2, 2), r.pt "Shivan Dragon" == some (3, 3)],
  p "Spinerock Tyrant and two targets" { field := ["Spinerock Tyrant"], hand := ["Boulder Dash"], theirs := ["Serra Angel"] } [.cast "Boulder Dash", .pick ["Serra Angel"], .pick ["player 1"]]
    fun r => [r.life 1 == 19, r.pt "Serra Angel" == some (4, 4)],
  p "Squawkroaster" { field := ["Squawkroaster", "Bear Cub", "Serra Angel"] } [.resolve] fun r => [r.pt "Squawkroaster" == some (3, 4)],
  p "Sting-Slinger" { field := ["Sting-Slinger"] } [.use "Sting-Slinger"] fun r => [r.life 1 == 18, r.pt "Sting-Slinger" == some (2, 2)],
  p "Tweeze" { hand := ["Tweeze", "Stab"], library := ["Opt"] } [.cast "Tweeze", .pick ["player 1"], .yes] fun r => [r.life 1 == 17, yard r "Stab" == 1, inHand r "Opt" == 1],
  p "Warren Torchmaster" { field := ["Warren Torchmaster"], hand := ["Bear Cub"] } [.cast "Bear Cub", .resolve, .wait .beginCombat, .yes, .pick ["Warren Torchmaster"], .pick ["Bear Cub"], .attack ["Bear Cub"], .wait .endCombat]
    fun r => [r.life 1 == 18, r.pt "Warren Torchmaster" == some (1, 1)] ]

end MTG.Test
