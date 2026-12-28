import MTG.Test.SOS.White

/-! # Scenarios for Secrets of Strixhaven: red -/

namespace MTG.Test.SOS
open MTG.Cards

private def allColors : List String := ["Plains", "Island", "Swamp", "Mountain", "Forest"]

private def red1 : List Test := [
  p "Ancestral Anger" { hand := ["Ancestral Anger"], field := ["Bear Cub"], yard := ["Ancestral Anger", "Ancestral Anger", "Opt"], theirYard := ["Ancestral Anger"] }
    [.cast "Ancestral Anger", .pick ["Bear Cub"]] fun r => [r.pt "Bear Cub" == some (5, 2), r.has "Bear Cub" .trample, r.handSize 0 == 1],
  p "Archaic's Agony with five colors" { hand := ["Archaic's Agony"], field := allColors, theirs := ["Bear Cub"], library := ["Stab", "Forest", "Opt", "Boltwave"], noLands := true }
    ([.cast "Archaic's Agony", .pick ["Bear Cub"], .resolve, .play "Forest"] ++ nextMain ++ [.cast "Opt", .pick []])
    fun r => [yard r "Bear Cub" == 1, onField r "Forest" == 2, exiled r "Stab" == 1, yard r "Opt" == 1, exiled r "Boltwave" == 0],
  p "Archaic's Agony with one color" { hand := ["Archaic's Agony"], field := only ["Mountain"] 5, theirs := ["Bear Cub"], library := ["Opt"], noLands := true }
    [.cast "Archaic's Agony", .pick ["Bear Cub"]] fun r => [damageOn r "Bear Cub" == [1], exiled r "Opt" == 0],
  p "Artistic Process, one creature" { hand := ["Artistic Process"], theirs := ["Serra Angel", "Bear Cub"] } [.cast "Artistic Process", .pick ["mode 0"], .pick ["Serra Angel"]]
    fun r => [yard r "Serra Angel" == 1, onField r "Bear Cub" == 1],
  p "Artistic Process, their creatures" { hand := ["Artistic Process"], field := ["Savannah Lions"], theirs := ["Serra Angel", "Bear Cub"] } [.cast "Artistic Process", .pick ["mode 1"]]
    fun r => [damageOn r "Serra Angel" == [2], yard r "Bear Cub" == 1, onField r "Savannah Lions" == 1],
  p "Artistic Process, an Elemental" { hand := ["Artistic Process"] } [.cast "Artistic Process", .pick ["mode 2"], .resolve, .attack ["Elemental"], .wait .endCombat]
    fun r => [r.life 1 == 17, r.has "Elemental" .flying, r.has "Elemental" .haste],
  p "Blazing Firesinger" { hand := ["Blazing Firesinger", "Fire Elemental"], field := only ["Mountain"] 6, noLands := true }
    [.cast "Blazing Firesinger", .resolve, .cast "Seething Song", .resolve, .cast "Fire Elemental"]
    fun r => [r.pt "Blazing Firesinger" == some (2, 3), onField r "Fire Elemental" == 1, tappedLands r == 6],
  p "Charging Strifeknight" { hand := ["Charging Strifeknight", "Opt"], library := ["Stab"] } [.cast "Charging Strifeknight", .resolve, .use "Charging Strifeknight", .pick ["Opt"]]
    fun r => [yard r "Opt" == 1, inHand r "Stab" == 1, r.tapped "Charging Strifeknight"],
  p "Choreographed Sparks copies a sorcery" { hand := ["Choreographed Sparks", "Boltwave"] }
    [.cast "Boltwave", .cast "Choreographed Sparks", .pick ["mode 0"], .pick ["Boltwave"]] fun r => [r.life 1 == 14],
  p "Choreographed Sparks copies a creature spell" { hand := ["Choreographed Sparks", "Bear Cub"] }
    [.cast "Bear Cub", .cast "Choreographed Sparks", .pick ["mode 1"], .pick ["Bear Cub"], .resolve, .attack ["Bear Cub"], .wait .endCombat]
    fun r => [onField r "Bear Cub" == 2, r.life 1 == 18, ((r.named .battlefield "Bear Cub").filter fun o => (r.game.env.chars o).hasKeyword .haste).length == 1],
  p "Choreographed Sparks and the end of the turn" { hand := ["Choreographed Sparks", "Bear Cub"] }
    [.cast "Bear Cub", .cast "Choreographed Sparks", .pick ["mode 1"], .pick ["Bear Cub"], .resolve, .wait .endStep, .resolve] fun r => [onField r "Bear Cub" == 1],
  p "Choreographed Sparks with both modes" { hand := ["Choreographed Sparks", "Bear Cub", "Burst Lightning"] }
    [.cast "Bear Cub", .cast "Burst Lightning", .no, .pick ["player 1"], .cast "Choreographed Sparks", .pick ["mode 0", "mode 1"], .pick ["Burst Lightning"], .pick ["Bear Cub"]]
    fun r => [onField r "Bear Cub" == 2, r.life 1 == 16],
  p "Choreographed Sparks can't be copied" { hand := ["Choreographed Sparks", "Choreographed Sparks", "Boltwave"], field := only ["Mountain"] 3 }
    [.cast "Boltwave", .cast "Choreographed Sparks", .pick ["mode 0"], .pick ["Boltwave"], .cast "Choreographed Sparks", .pick ["mode 0"], .pick ["Choreographed Sparks"]]
    fun r => [r.life 1 == 14, yard r "Choreographed Sparks" == 2],
  p "Duel Tactics" { hand := ["Duel Tactics"], field := ["Swab Goblin"], theirs := ["Bear Cub", "Savannah Lions"] }
    [.cast "Duel Tactics", .pick ["Bear Cub"], .resolve, .cast "Duel Tactics", .pick ["Savannah Lions"]]
    fun r => [damageOn r "Bear Cub" == [1], !canBlock r "Bear Cub" "Swab Goblin", yard r "Savannah Lions" == 1, exiled r "Duel Tactics" == 1, tappedLands r == 3],
  p "Emeritus of Conflict" { field := ["Emeritus of Conflict"], hand := ["Opt", "Opt", "Opt"] }
    [.cast "Opt", .resolve, .cast "Opt", .resolve, .cast "Opt", .resolve, .cast "Lightning Bolt", .pick ["player 1"]]
    fun r => [r.life 1 == 17, r.has "Emeritus of Conflict" .firstStrike, exiled r "Lightning Bolt" == 0],
  p "Emeritus of Conflict after two spells" { field := ["Emeritus of Conflict"], hand := ["Opt", "Opt"] } [.cast "Opt", .resolve, .cast "Opt"] fun r => [exiled r "Lightning Bolt" == 0],
  p "Expressive Firedancer" { field := ["Expressive Firedancer"], hand := ["Opt"] } [.cast "Opt"]
    fun r => [r.pt "Expressive Firedancer" == some (3, 3), !r.has "Expressive Firedancer" .doubleStrike],
  p "Expressive Firedancer and a costly spell" { field := ["Expressive Firedancer"], hand := ["Muse's Encouragement"] } [.cast "Muse's Encouragement"]
    fun r => [r.pt "Expressive Firedancer" == some (3, 3), r.has "Expressive Firedancer" .doubleStrike],
  p "Flashback" { hand := ["Flashback"], yard := ["Boltwave", "Opt"] } [.cast "Flashback", .pick ["Boltwave"], .resolve, .cast "Boltwave"]
    fun r => [r.life 1 == 17, exiled r "Boltwave" == 1, yard r "Opt" == 1, tappedLands r == 2],
  p "Garrison Excavator" { field := ["Garrison Excavator"], yard := ["Dig Site Inventory", "Bear Cub", "Savannah Lions"], hand := ["Macabre Waltz"] }
    [.cast "Dig Site Inventory", .pick ["Garrison Excavator"], .resolve, .cast "Macabre Waltz", .pick ["Bear Cub", "Savannah Lions"]]
    fun r => [onField r "Spirit" == 2, r.pt "Spirit" == some (2, 2), r.has "Garrison Excavator" .menace],
  p "Goblin Glasswright" { hand := ["Goblin Glasswright"] } [.cast "Goblin Glasswright", .resolve, .cast "Craft with Pride"]
    fun r => [r.pt "Goblin Glasswright" == some (2, 2), onField r "Treasure" == 1],
  p "Heated Argument" { hand := ["Heated Argument"], theirs := ["Serra Angel"], yard := ["Opt"] } [.cast "Heated Argument", .pick ["Serra Angel"], .yes]
    fun r => [yard r "Serra Angel" == 1, r.life 1 == 18, exiled r "Opt" == 1],
  p "Heated Argument without exiling" { hand := ["Heated Argument"], theirs := ["Serra Angel"], yard := ["Opt"] } [.cast "Heated Argument", .pick ["Serra Angel"], .no]
    fun r => [yard r "Serra Angel" == 1, r.life 1 == 20, yard r "Opt" == 1],
  p "Impractical Joke" { hand := ["Impractical Joke"], theirs := ["Crystal Barricade", "Bear Cub"] } [.cast "Impractical Joke", .pick ["Bear Cub"]] fun r => [yard r "Bear Cub" == 1],
  p "Impractical Joke without a target" { hand := ["Impractical Joke", "Slagstorm"], theirs := ["Crystal Barricade", "Bear Cub"] }
    [.cast "Impractical Joke", .pick [], .resolve, .cast "Slagstorm", .pick ["mode 0"]] fun r => [yard r "Bear Cub" == 1],
  p "Improvisation Capstone" { hand := ["Improvisation Capstone"], library := ["Opt", "Forest", "Quick Study", "Boltwave"] }
    [.cast "Improvisation Capstone", .pick ["Opt"], .pick ["Quick Study"]]
    fun r => [r.handSize 0 == 3, inHand r "Boltwave" == 1, exiled r "Forest" == 1, yard r "Opt" == 1, exiled r "Improvisation Capstone" == 1, tappedLands r == 7],
  p "Improvisation Capstone again" { hand := ["Improvisation Capstone"], library := ["Serra Angel", "Forest", "Serra Angel"] }
    ([.cast "Improvisation Capstone", .pick []] ++ nextMain ++ [.yes, .pick ["Serra Angel"]])
    fun r => [exiled r "Serra Angel" == 1, onField r "Serra Angel" == 1, inHand r "Forest" == 1] ]

private def red2 : List Test := [
  p "Living History" { hand := ["Living History", "Dig Site Inventory"], field := ["Bear Cub", "Savannah Lions"] }
    [.cast "Living History", .resolve, .cast "Dig Site Inventory", .pick ["Bear Cub"], .resolve, .cast "Dig Site Inventory", .pick ["Bear Cub"], .resolve,
      .attack ["Bear Cub"], .resolve, .wait .endCombat]
    fun r => [onField r "Spirit" == 1, r.life 1 == 14, r.pt "Savannah Lions" == some (2, 1)],
  p "Living History when no card left" { field := ["Living History", "Bear Cub"], yard := ["Opt"] } [.attack ["Bear Cub"], .wait .endCombat] fun r => [r.life 1 == 18],
  p "Maelstrom Artisan" { hand := ["Maelstrom Artisan"], theirs := ["Titan's Grave"] }
    [.cast "Maelstrom Artisan", .resolve, .cast "Rocket Volley", .pick ["Forest", "Titan's Grave"], .resolve, .attack ["Maelstrom Artisan"], .wait .endCombat]
    fun r => [yard r "Titan's Grave" == 1, landCount r 1 == 15, r.life 1 == 17],
  p "Magmablood Archaic with one color" { hand := ["Magmablood Archaic"], field := only ["Mountain"] 3, noLands := true } [.cast "Magmablood Archaic"]
    fun r => [r.pt "Magmablood Archaic" == some (3, 3), r.has "Magmablood Archaic" .reach, r.has "Magmablood Archaic" .trample],
  p "Magmablood Archaic with five colors" { hand := ["Magmablood Archaic"], field := allColors, noLands := true } [.cast "Magmablood Archaic"]
    fun r => [r.pt "Magmablood Archaic" == some (7, 7), tappedLands r == 5],
  p "Magmablood Archaic and a two-color spell" { field := ["Magmablood Archaic", "Bear Cub"], hand := ["Boros Charm"], theirs := ["Savannah Lions"] }
    [.cast "Boros Charm", .pick ["mode 0"], .pick ["player 1"]]
    fun r => [r.pt "Magmablood Archaic" == some (4, 2), r.pt "Bear Cub" == some (4, 2), r.pt "Savannah Lions" == some (2, 1), r.life 1 == 16],
  p "Mica, Reader of Ruins" { field := ["Mica, Reader of Ruins", "Goldvein Pick"], hand := ["Burst Lightning"], theirs := ["Bear Cub"] }
    [.cast "Burst Lightning", .no, .pick ["player 1"], .yes, .pick ["Bear Cub"]]
    fun r => [yard r "Goldvein Pick" == 1, r.life 1 == 18, yard r "Bear Cub" == 1],
  p "Mica, Reader of Ruins without a sacrifice" { field := ["Mica, Reader of Ruins", "Goldvein Pick"], hand := ["Boltwave"] } [.cast "Boltwave", .no]
    fun r => [onField r "Goldvein Pick" == 1, r.life 1 == 17],
  p "Mica, Reader of Ruins, ward" { field := ["Mica, Reader of Ruins"], theirHand := ["Hero's Downfall"] } []
    (fun r => [yard r "Mica, Reader of Ruins" == 1, r.life 1 == 17]) [.cast "Hero's Downfall", .pick ["Mica, Reader of Ruins"], .yes],
  p "Molten-Core Maestro" { field := "Molten-Core Maestro" :: only ["Island"] 5, hand := ["Muse's Encouragement", "Brazen Scourge"], noLands := true }
    [.cast "Muse's Encouragement", .pick [], .resolve, .cast "Brazen Scourge"]
    fun r => [r.pt "Molten-Core Maestro" == some (3, 3), r.has "Molten-Core Maestro" .menace, onField r "Brazen Scourge" == 1],
  p "Molten-Core Maestro and a cheap spell" { field := ["Molten-Core Maestro", "Island"], hand := ["Opt", "Boltwave"], noLands := true } [.cast "Opt", .pick [], .resolve, .wait .main2]
    fun r => [r.pt "Molten-Core Maestro" == some (3, 3), (r.game.player 0).mana.isEmpty],
  p "Pigment Wrangler" { hand := ["Pigment Wrangler", "Boltwave", "Burst Lightning"], field := only ["Mountain"] 2, theirs := ["Bear Cub"] }
    [.cast "Pigment Wrangler", .resolve, .cast "Striking Palette", .resolve, .cast "Burst Lightning", .no, .pick ["player 1"], .pick ["Bear Cub"], .resolve, .cast "Boltwave"]
    fun r => [r.has "Pigment Wrangler" .flying, yard r "Bear Cub" == 1, r.life 1 == 15],
  p "Rearing Embermare" { hand := ["Rearing Embermare"] } [.cast "Rearing Embermare", .resolve, .attack ["Rearing Embermare"], .wait .endCombat]
    fun r => [r.life 1 == 16, r.has "Rearing Embermare" .reach],
  p "Rubble Rouser" { hand := ["Rubble Rouser", "Opt", "Stab"], library := ["Forest"] } [.cast "Rubble Rouser", .yes, .pick ["Stab"]]
    fun r => [yard r "Stab" == 1, inHand r "Forest" == 1, r.handSize 0 == 2, r.pt "Rubble Rouser" == some (1, 4)],
  p "Rubble Rouser without a discard" { hand := ["Rubble Rouser", "Stab"] } [.cast "Rubble Rouser", .no] fun r => [inHand r "Stab" == 1, r.handSize 0 == 1],
  p "Rubble Rouser for mana" { field := ["Rubble Rouser"], hand := ["Boltwave"], yard := ["Opt", "Forest"], noLands := true }
    [.special "use Rubble Rouser", .pick ["Forest"], .cast "Boltwave"] fun r => [exiled r "Forest" == 1, yard r "Opt" == 1, r.life 1 == 16, r.tapped "Rubble Rouser"],
  p "Steal the Show, new cards" { hand := ["Steal the Show"], theirHand := ["Opt", "Stab", "Forest"] } [.cast "Steal the Show", .pick ["mode 0"], .pick ["player 1"]]
    (fun r => [yard r "Opt" == 1, yard r "Forest" == 1, inHand r "Stab" 1 == 1, r.handSize 1 == 3]) [.pick ["Opt", "Forest"]],
  p "Steal the Show, damage" { hand := ["Steal the Show"], yard := ["Opt", "Boltwave", "Bear Cub"], theirs := ["Magnigoth Sentry"] }
    [.cast "Steal the Show", .pick ["mode 1"], .pick ["Magnigoth Sentry"]] fun r => [damageOn r "Magnigoth Sentry" == [2]],
  p "Steal the Show with both modes" { hand := ["Steal the Show", "Stab", "Boltwave", "Forest"], theirs := ["Bear Cub"] }
    [.cast "Steal the Show", .pick ["mode 0", "mode 1"], .pick ["player 0"], .pick ["Bear Cub"], .pick ["Stab", "Boltwave"]]
    fun r => [yard r "Bear Cub" == 1, r.handSize 0 == 3, inHand r "Forest" == 1],
  p "Strife Scholar" { hand := ["Strife Scholar"] } [.cast "Strife Scholar", .resolve, .cast "Awaken the Ages"]
    fun r => [r.pt "Strife Scholar" == some (3, 2), onField r "Spirit" == 2, tappedLands r == 9],
  p "Strife Scholar, ward" { field := ["Strife Scholar"], theirHand := ["Unsummon"] } []
    (fun r => [inHand r "Strife Scholar" == 1, r.life 1 == 18]) [.cast "Unsummon", .pick ["Strife Scholar"], .yes],
  p "Tablet of Discovery" { hand := ["Tablet of Discovery"], library := ["Forest", "Opt"] } [.cast "Tablet of Discovery", .resolve, .play "Forest"]
    fun r => [landCount r == 16, r.handSize 0 == 0, onTop r 1 == ["Opt"]],
  p "Tablet of Discovery for one mana" { field := ["Tablet of Discovery", "Island"], hand := ["Swab Goblin"], noLands := true } [.cast "Swab Goblin"]
    fun r => [onField r "Swab Goblin" == 1, r.tapped "Tablet of Discovery"],
  p "Tablet of Discovery for a sorcery" { field := ["Tablet of Discovery", "Island"], hand := ["Slagstorm"], noLands := true } [.special "use Tablet of Discovery", .cast "Slagstorm", .pick ["mode 1"]]
    (fun r => [r.life 1 == 17, r.life 0 == 17]) (fix := withoutAbility "Tablet of Discovery" 1),
  p "Tablet of Discovery, two mana but not for a creature" { field := ["Tablet of Discovery", "Island"], hand := ["Brazen Scourge"], noLands := true } [.special "use Tablet of Discovery", .cast "Brazen Scourge", .wait .main2]
    (fun r => [r.tapped "Tablet of Discovery", inHand r "Brazen Scourge" == 1]) (fix := withoutAbility "Tablet of Discovery" 1),
  p "Tackle Artist" { field := ["Tackle Artist"], hand := ["Opt", "Muse's Encouragement"] }
    [.cast "Opt", .resolve, .cast "Muse's Encouragement"] fun r => [r.counters "Tackle Artist" .p1p1 == 3, r.pt "Tackle Artist" == some (7, 6), r.has "Tackle Artist" .trample],
  p "Thunderdrum Soloist" { field := ["Thunderdrum Soloist"], hand := ["Opt", "Muse's Encouragement"] }
    [.cast "Opt", .resolve, .cast "Muse's Encouragement"] fun r => [r.life 1 == 16, r.has "Thunderdrum Soloist" .reach],
  p "Tome Blast" { hand := ["Tome Blast"], theirs := ["Bear Cub"] } [.cast "Tome Blast", .pick ["Bear Cub"], .resolve, .cast "Tome Blast", .pick ["player 1"]]
    fun r => [yard r "Bear Cub" == 1, r.life 1 == 18, exiled r "Tome Blast" == 1, tappedLands r == 7],
  p "Unsubtle Mockery" { hand := ["Unsubtle Mockery"], theirs := ["Serra Angel"], library := ["Opt"] } [.cast "Unsubtle Mockery", .pick ["Serra Angel"], .pick ["Opt"]]
    fun r => [yard r "Serra Angel" == 1, yard r "Opt" == 1],
  p "Zealous Lorecaster" { hand := ["Zealous Lorecaster"], yard := ["Opt", "Bear Cub"] } [.cast "Zealous Lorecaster", .pick ["Bear Cub", "Opt"]]
    fun r => [r.pt "Zealous Lorecaster" == some (4, 4), inHand r "Opt" == 1, yard r "Bear Cub" == 1] ]

def red : List Test := red1 ++ red2

end MTG.Test.SOS
