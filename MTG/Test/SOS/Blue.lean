import MTG.Test.SOS.White

/-! # Scenarios for Secrets of Strixhaven: blue -/

namespace MTG.Test.SOS
open MTG.Cards

private def yardSize (r : Result) (p : PlayerId) : Nat := (r.game.player p).graveyard.length
private def manaLeft (r : Result) : Nat := (r.game.player 0).mana.length

private def blue1 : List Test := [
  p "Banishing Betrayal" { hand := ["Banishing Betrayal"], theirs := ["Phyrexian Arena"], library := ["Opt", "Stab"] }
    [.cast "Banishing Betrayal", .pick ["Forest", "Phyrexian Arena"], .pick ["Opt"]]
    fun r => [inHand r "Phyrexian Arena" 1 == 1, yard r "Opt" == 1, onTop r 1 == ["Stab"]],
  p "Brush Off a sorcery" { field := only ["Island"] 2, hand := ["Brush Off"], theirHand := ["Opt"], theirs := ["Island"], noLands := true }
    [.cast "Brush Off", .pick ["Opt"]] (fun r => [yard r "Opt" == 1, tappedLands r == 2, r.handSize 1 == 0]) [.cast "Opt"],
  p "Brush Off a creature spell" { hand := ["Brush Off"], theirHand := ["Elementalist Adept"] }
    [.cast "Brush Off", .pick ["Elementalist Adept"]] (fun r => [yard r "Elementalist Adept" == 1, tappedLands r == 4]) [.cast "Elementalist Adept"],
  p "Campus Composer" { hand := ["Campus Composer"] } [.cast "Campus Composer", .resolve, .cast "Aqueous Aria"]
    fun r => [r.pt "Campus Composer" == some (3, 4), r.pt "Elemental" == some (3, 3), r.has "Elemental" .flying, exiled r "Aqueous Aria" == 0, tappedLands r == 9],
  p "Campus Composer, ward" { field := ["Campus Composer"], theirHand := ["Unsummon"] } []
    (fun r => [inHand r "Campus Composer" == 1, tappedLands r 1 == 3]) [.cast "Unsummon", .pick ["Campus Composer"], .yes],
  p "Chase Inspiration" { field := ["Bear Cub", "Swab Goblin"], hand := ["Chase Inspiration"], theirHand := ["Hero's Downfall"] }
    [.cast "Chase Inspiration", .pick ["Bear Cub"], .resolve, .wait .main2]
    (fun r => [r.pt "Bear Cub" == some (2, 5), r.has "Bear Cub" .hexproof, onField r "Swab Goblin" == 0]) [.wait .main2, .cast "Hero's Downfall", .pick ["Bear Cub", "Swab Goblin"]],
  p "Deluge Virtuoso" { hand := ["Deluge Virtuoso", "Opt"], field := ["Swab Goblin"], theirs := ["Bear Cub"] }
    [.cast "Deluge Virtuoso", .pick ["Swab Goblin", "Bear Cub"], .resolve, .cast "Opt"]
    fun r => [r.tapped "Bear Cub", r.counters "Bear Cub" .stun == 1, r.pt "Deluge Virtuoso" == some (3, 3)],
  p "Deluge Virtuoso and a costly spell" { field := ["Deluge Virtuoso"], hand := ["Muse's Encouragement", "Serra Angel"] }
    [.cast "Muse's Encouragement", .pick [], .resolve, .cast "Serra Angel"] fun r => [r.pt "Deluge Virtuoso" == some (4, 4)],
  p "Divergent Equation" { hand := ["Divergent Equation"], yard := ["Opt", "Stab", "Bear Cub", "Boltwave"] }
    [.cast "Divergent Equation", .num 2, .pick ["Opt", "Boltwave"]]
    fun r => [inHand r "Opt" == 1, inHand r "Boltwave" == 1, yard r "Stab" == 1, exiled r "Divergent Equation" == 1, tappedLands r == 5],
  p "Divergent Equation with fewer targets" { hand := ["Divergent Equation"], yard := ["Opt", "Stab", "Bear Cub"] }
    [.cast "Divergent Equation", .num 2, .pick ["Stab"]] fun r => [r.handSize 0 == 1, yard r "Opt" == 1, inHand r "Stab" == 1],
  p "Echocasting Symposium" { hand := ["Echocasting Symposium"], field := ["Bear Cub", "Elite Interceptor"] }
    ([.cast "Echocasting Symposium", .pick ["player 1"], .pick ["Bear Cub"]] ++ nextMain ++ [.yes, .pick ["player 0"], .pick ["Bear Cub"]])
    fun r => [r.count .battlefield "Bear Cub" (some 1) == 1, r.count .battlefield "Bear Cub" (some 0) == 2, exiled r "Echocasting Symposium" == 1],
  p "Emeritus of Ideation" { hand := ["Emeritus of Ideation"] } [.cast "Emeritus of Ideation", .resolve, .cast "Ancestral Recall", .pick ["player 1"]]
    fun r => [r.pt "Emeritus of Ideation" == some (5, 5), r.has "Emeritus of Ideation" .flying, r.handSize 1 == 3, exiled r "Ancestral Recall" == 0],
  p "Emeritus of Ideation attacks" { field := ["Emeritus of Ideation"], yard := only ["Opt"] 9 }
    [.attack ["Emeritus of Ideation"], .yes, .pick (only ["Opt"] 8), .wait .endCombat, .cast "Ancestral Recall", .pick ["player 0"]]
    fun r => [r.life 1 == 15, exiled r "Opt" == 8, r.handSize 0 == 3],
  p "Emeritus of Ideation attacks with a small graveyard" { field := ["Emeritus of Ideation"], yard := only ["Opt"] 7 }
    [.attack ["Emeritus of Ideation"], .yes, .wait .endCombat] fun r => [yard r "Opt" == 7, exiled r "Ancestral Recall" == 0],
  p "Encouraging Aviator" { field := ["Encouraging Aviator", "Bear Cub"], theirs := ["Magnigoth Sentry", "Fire Elemental"] }
    [.attack ["Encouraging Aviator", "Bear Cub"], .resolve, .cast "Jump", .pick ["Bear Cub"], .wait .endCombat]
    (fun r => [r.life 1 == 16, r.has "Bear Cub" .flying, r.has "Encouraging Aviator" .flying]) [.block [("Fire Elemental", "Bear Cub")]],
  p "Exhibition Tidecaller" { field := ["Exhibition Tidecaller"], hand := ["Opt", "Muse's Encouragement"] }
    [.cast "Opt", .pick ["player 1"], .resolve, .cast "Muse's Encouragement", .pick ["player 0"], .pick []]
    fun r => [yardSize r 1 == 3, yardSize r 0 == 12],
  p "Flow State" { hand := ["Flow State"], library := ["Opt", "Stab", "Bear Cub", "Forest"], yard := ["Opt", "Bear Cub"] }
    [.cast "Flow State", .pick ["Bear Cub"], .pick ["Stab", "Opt"]]
    fun r => [inHand r "Bear Cub" == 1, r.handSize 0 == 1, onTop r 1 == ["Forest"], ((onTop r 20).reverse.take 2) == ["Opt", "Stab"]],
  p "Flow State with an instant and a sorcery" { hand := ["Flow State"], library := ["Opt", "Stab", "Bear Cub", "Forest"], yard := ["Opt", "Boltwave"] }
    [.cast "Flow State", .pick ["Bear Cub", "Opt"]]
    fun r => [inHand r "Bear Cub" == 1, inHand r "Opt" == 1, r.handSize 0 == 2, onTop r 1 == ["Forest"]],
  p "Fractal Anomaly" { hand := ["Quick Study", "Fractal Anomaly"] } [.cast "Quick Study", .resolve, .cast "Fractal Anomaly"]
    fun r => [r.pt "Fractal" == some (2, 2), r.counters "Fractal" .p1p1 == 2],
  p "Fractal Anomaly before any draw" { hand := ["Fractal Anomaly"] } [.cast "Fractal Anomaly"] fun r => [onField r "Fractal" == 0, yard r "Fractal Anomaly" == 1],
  p "Fractalize" { hand := ["Fractalize"], field := ["Bear Cub"] } [.cast "Fractalize", .num 2, .pick ["Bear Cub"]]
    (fun r => [r.pt "Bear Cub" == some (4, 4), hasType r "Bear Cub" .fractal, !hasType r "Bear Cub" .bear,
      (r.named .battlefield "Bear Cub").all fun o => (r.game.env.chars o).colors == [.green, .blue] || (r.game.env.chars o).colors == [.blue, .green]])
    (fix := withCounters "Bear Cub" .p1p1 1),
  p "Harmonized Trio" { field := ["Harmonized Trio", "Bear Cub", "Savannah Lions"], library := ["Opt", "Stab", "Boltwave", "Forest"], hand := ["Swab Goblin"] }
    [.use "Harmonized Trio", .pick ["Bear Cub", "Savannah Lions"], .resolve, .cast "Brainstorm", .pick ["Swab Goblin", "Stab"], .pick ["Stab", "Swab Goblin"]]
    fun r => [r.tapped "Harmonized Trio", r.tapped "Bear Cub", r.tapped "Savannah Lions", inHand r "Opt" == 1, inHand r "Boltwave" == 1, r.handSize 0 == 2,
      onTop r 3 == ["Stab", "Swab Goblin", "Forest"]],
  p "Harmonized Trio with one helper" { field := ["Harmonized Trio", "Bear Cub"] } [.use "Harmonized Trio", .wait .main2]
    fun r => [exiled r "Brainstorm" == 0, !r.tapped "Harmonized Trio", !r.tapped "Bear Cub"],
  p "Homesickness" { hand := ["Homesickness"], theirs := ["Bear Cub", "Serra Angel", "Swab Goblin"] }
    [.cast "Homesickness", .pick ["player 0"], .pick ["Bear Cub", "Serra Angel"]]
    fun r => [r.handSize 0 == 2, r.tapped "Bear Cub", r.counters "Bear Cub" .stun == 1, r.tapped "Serra Angel", r.counters "Serra Angel" .stun == 1, !r.tapped "Swab Goblin"],
  p "Hydro-Channeler" { field := ["Hydro-Channeler"], hand := ["Opt"], noLands := true } [.cast "Opt"] fun r => [r.tapped "Hydro-Channeler", r.handSize 0 == 1],
  p "Hydro-Channeler, any color" { field := ["Hydro-Channeler", "Forest"], hand := ["Interjection"], noLands := true }
    [.special "use Hydro-Channeler", .cast "Interjection", .pick ["Hydro-Channeler"]]
    (fun r => [r.tapped "Hydro-Channeler", r.tapped "Forest", r.pt "Hydro-Channeler" == some (3, 5)]) (fix := withoutAbility "Hydro-Channeler" 0),
  p "Hydro-Channeler and a creature spell" { field := ["Hydro-Channeler"], hand := ["Aegis Turtle"], noLands := true } [.special "use Hydro-Channeler", .wait .main2]
    fun r => [r.tapped "Hydro-Channeler", inHand r "Aegis Turtle" == 1] ]

private def blue2 : List Test := [
  p "Jadzi, Steward of Fate" { hand := ["Jadzi, Steward of Fate", "Opt"], library := ["Stab", "Forest"], field := ["Fractal Mascot"] }
    [.cast "Jadzi, Steward of Fate", .pick ["Opt", "Stab"], .resolve, .cast "Oracle's Gift", .num 2]
    fun r => [r.pt "Jadzi, Steward of Fate" == some (2, 4), inHand r "Forest" == 1, r.handSize 0 == 1, yard r "Opt" == 1, onField r "Fractal" == 2, r.pt "Fractal" == some (2, 2),
      r.counters "Fractal Mascot" .p1p1 == 2, tappedLands r == 8],
  p "Landscape Painter" { hand := ["Landscape Painter"] } [.cast "Landscape Painter", .resolve, .cast "Vibrant Idea"]
    fun r => [r.pt "Landscape Painter" == some (2, 1), r.handSize 0 == 2, tappedLands r == 7],
  p "Mana Sculpt" { hand := ["Mana Sculpt", "Heraldic Banner"], field := "Elementalist Adept" :: only ["Island"] 3, theirs := only ["Island"] 3, theirHand := ["Quick Study"], noLands := true }
    [.cast "Mana Sculpt", .pick ["Quick Study"], .resolve, .wait .main2, .resolve, .cast "Heraldic Banner", .pick ["blue"]]
    (fun r => [yard r "Quick Study" == 1, r.handSize 1 == 0, onField r "Heraldic Banner" == 1, tappedLands r == 3, manaLeft r == 0]) [.cast "Quick Study"],
  p "Mana Sculpt without a Wizard" { hand := ["Mana Sculpt", "Goldvein Pick"], field := "Bear Cub" :: only ["Island"] 3, theirHand := ["Quick Study"], theirs := only ["Island"] 3, noLands := true }
    [.cast "Mana Sculpt", .pick ["Quick Study"], .resolve, .wait .main2, .resolve, .wait .endStep]
    (fun r => [yard r "Quick Study" == 1, manaLeft r == 0, inHand r "Goldvein Pick" == 1]) [.cast "Quick Study"],
  p "Mathemagics" { hand := ["Mathemagics"] } [.cast "Mathemagics", .num 3, .pick ["player 1"]] fun r => [r.handSize 1 == 8, tappedLands r == 8],
  p "Mathemagics for 0" { hand := ["Mathemagics"] } [.cast "Mathemagics", .num 0, .pick ["player 0"]] fun r => [r.handSize 0 == 1, tappedLands r == 2],
  p "Matterbending Mage" { hand := ["Matterbending Mage", "Fractalize"], field := ["Swab Goblin"], theirs := ["Bear Cub", "Savannah Lions"] }
    [.cast "Matterbending Mage", .pick ["Bear Cub"], .resolve, .cast "Fractalize", .num 0, .pick ["Swab Goblin"]]
    fun r => [inHand r "Bear Cub" 1 == 1, onField r "Matterbending Mage" == 1, !canBlock r "Savannah Lions" "Matterbending Mage", canBlock r "Savannah Lions" "Swab Goblin"],
  p "Matterbending Mage and a spell without X" { hand := ["Matterbending Mage", "Opt"], theirs := ["Savannah Lions"] }
    [.cast "Matterbending Mage", .pick [], .resolve, .cast "Opt"] fun r => [onField r "Savannah Lions" == 1, canBlock r "Savannah Lions" "Matterbending Mage"],
  p "Muse Seeker" { field := ["Muse Seeker"], hand := ["Banishing Betrayal"], library := ["Opt", "Bear Cub", "Stab"], theirs := ["Bear Cub"] }
    [.cast "Banishing Betrayal", .pick ["Bear Cub"], .pick []]
    fun r => [r.handSize 0 == 0, yard r "Opt" == 1, inHand r "Bear Cub" 1 == 1],
  p "Muse Seeker and a costly spell" { field := ["Muse Seeker"], hand := ["Muse's Encouragement"], library := ["Opt"] }
    [.cast "Muse's Encouragement", .pick []] fun r => [inHand r "Opt" == 1, r.handSize 0 == 1, onField r "Elemental" == 1],
  p "Muse's Encouragement" { hand := ["Muse's Encouragement"], library := ["Opt", "Stab", "Forest"] } [.cast "Muse's Encouragement", .pick ["Opt", "Stab"]]
    fun r => [r.pt "Elemental" == some (3, 3), r.has "Elemental" .flying, yard r "Opt" == 1, yard r "Stab" == 1, onTop r 1 == ["Forest"]],
  p "Orysa, Tide Choreographer" { hand := ["Orysa, Tide Choreographer"], field := ["Aegis Turtle", "Aegis Turtle"] } [.cast "Orysa, Tide Choreographer"]
    fun r => [r.pt "Orysa, Tide Choreographer" == some (2, 2), r.handSize 0 == 2, tappedLands r == 2],
  p "Orysa, Tide Choreographer at full price" { hand := ["Orysa, Tide Choreographer"], field := ["Aegis Turtle", "Serra Angel"], theirs := ["Aegis Turtle"] }
    [.cast "Orysa, Tide Choreographer"] fun r => [r.handSize 0 == 2, tappedLands r == 5],
  p "Pensive Professor" { field := ["Pensive Professor"], hand := ["Opt", "Dig Site Inventory", "Bear Cub"] }
    [.cast "Opt", .resolve, .cast "Dig Site Inventory", .pick ["Pensive Professor"], .resolve, .cast "Bear Cub"]
    fun r => [r.pt "Pensive Professor" == some (2, 4), r.handSize 0 == 3],
  p "Procrastinate" { hand := ["Procrastinate"], theirs := ["Bear Cub"] } [.cast "Procrastinate", .num 2, .pick ["Bear Cub"]]
    fun r => [r.tapped "Bear Cub", r.counters "Bear Cub" .stun == 4, tappedLands r == 3],
  p "Run Behind on an attacker" { hand := ["Run Behind"], field := ["Bear Cub"] }
    [.attack ["Bear Cub"], .wait .declareAttackers, .cast "Run Behind", .pick ["Bear Cub"], .pick ["bottom"], .wait .endCombat]
    fun r => [tappedLands r == 3, (onTop r 30).getLast? == some "Bear Cub", r.life 1 == 20],
  p "Run Behind on another creature" { hand := ["Run Behind"], theirs := ["Bear Cub"] } [.cast "Run Behind", .pick ["Bear Cub"]]
    (fun r => [tappedLands r == 4, onTop r 1 1 == ["Bear Cub"]]) [.pick ["top"]],
  p "Skycoach Conductor" { hand := ["Skycoach Conductor"], field := ["Eager Glyphmage"] }
    ([.wait .endStep, .wait .upkeep, .cast "Skycoach Conductor", .resolve, .cast "All Aboard", .pick ["Skycoach Conductor", "Eager Glyphmage"]])
    fun r => [r.has "Skycoach Conductor" .flying, r.has "Skycoach Conductor" .vigilance, onField r "Eager Glyphmage" == 1, onField r "Inkling" == 1, exiled r "All Aboard" == 0],
  p "Spellbook Seeker" { hand := ["Spellbook Seeker", "Opt"], library := ["Stab", "Forest"] }
    [.cast "Spellbook Seeker", .resolve, .cast "Careful Study", .pick ["Opt", "Forest"]]
    fun r => [r.pt "Spellbook Seeker" == some (3, 3), r.has "Spellbook Seeker" .flying, inHand r "Stab" == 1, r.handSize 0 == 1, yard r "Opt" == 1],
  p "Tester of the Tangential" { field := ["Tester of the Tangential", "Bear Cub"], hand := ["Swab Goblin"] }
    [.cast "Swab Goblin", .resolve, .wait .beginCombat, .yes, .num 1, .pick ["Bear Cub"], .wait .main2]
    fun r => [r.pt "Tester of the Tangential" == some (1, 1), r.pt "Bear Cub" == some (3, 3), tappedLands r == 3],
  p "Tester of the Tangential doesn't pay" { field := ["Tester of the Tangential", "Bear Cub"] } [.wait .beginCombat, .no, .wait .main2]
    (fun r => [r.pt "Tester of the Tangential" == some (4, 4), r.pt "Bear Cub" == some (2, 2), tappedLands r == 0]) (fix := withCounters "Tester of the Tangential" .p1p1 3),
  p "Textbook Tabulator" { hand := ["Textbook Tabulator", "Opt"], library := ["Forest", "Stab", "Bear Cub"] }
    [.cast "Textbook Tabulator", .pick ["Forest"], .resolve, .cast "Opt", .pick []]
    fun r => [r.pt "Textbook Tabulator" == some (1, 4), yard r "Forest" == 1, inHand r "Stab" == 1],
  p "Wisdom of Ages" { hand := ["Wisdom of Ages"], yard := only ["Opt"] 6 ++ ["Boltwave", "Stab", "Stab", "Bear Cub"] }
    [.cast "Wisdom of Ages", .resolve, .wait .endStep, .wait .upkeep]
    fun r => [r.handSize 0 == 9, inHand r "Opt" == 6, inHand r "Boltwave" == 1, yard r "Bear Cub" == 1, exiled r "Wisdom of Ages" == 1] ]

def blue : List Test := blue1 ++ blue2

end MTG.Test.SOS
