import MTG.Test.LorwynRulings

/-! # Scenarios for Reality Fracture: green cards -/

namespace MTG.Test.FRA
open MTG.Cards

/-- There is one Jace token, with this many loyalty counters. -/
private def jaceHas (r : Result) (n : Nat) : Bool := onField r "Jace" == 1 && r.counters "Jace" .loyalty == n
private def loyal (n : String) (k : Nat) : Game → Game := withCounters n .loyalty k
private def isType (r : Result) (n : String) (t : CardType) : Bool := (r.named .battlefield n).any fun o => (r.game.env.chars o).hasType t

private def common : List Test := [
  p "Arcane Amphisbaena" { hand := ["Arcane Amphisbaena"] } [.cast "Arcane Amphisbaena"] fun r => [jaceHas r 2, r.has "Arcane Amphisbaena" .deathtouch],
  p "Bestial Incursion" { hand := ["Bestial Incursion"] } [.cast "Bestial Incursion"] fun r => [r.pt "Beast" == some (4, 4), r.has "Beast" .trample],
  p "Bestial Incursion from the graveyard" { yard := ["Bestial Incursion"] } [.cast "Bestial Incursion"]
    fun r => [onField r "Beast" == 1, tappedLands r == 6, exiled r "Bestial Incursion" == 1],
  p "Budding Insurgent and a legendary enchantment" { field := ["Budding Insurgent"], theirs := ["Way of the Healer"] } [.use "Budding Insurgent", .pick ["Way of the Healer"]]
    fun r => [yard r "Way of the Healer" == 1, r.handSize 0 == 1, yard r "Budding Insurgent" == 1],
  p "Budding Insurgent and a legendary artifact" { field := ["Budding Insurgent"], theirs := ["Gideon's Memorial"] } [.use "Budding Insurgent", .pick ["Gideon's Memorial"]]
    fun r => [yard r "Gideon's Memorial" == 1, r.handSize 0 == 0],
  p "Carnivorous Cultivator and Enroot" { hand := ["Carnivorous Cultivator"], library := ["Opt", "Forest"] }
    [.cast "Carnivorous Cultivator", .resolve, .cast "Enroot", .pick ["Forest"]] fun r => [yard r "Forest" == 1, r.has "Carnivorous Cultivator" .deathtouch],
  p "Carnivorous Cultivator hits" { field := ["Carnivorous Cultivator"], yard := ["Opt", "Forest"] } [.attack ["Carnivorous Cultivator"], .pick ["Forest"], .wait .endCombat]
    fun r => [inHand r "Forest" == 1, yard r "Opt" == 1, r.life 1 == 18],
  p "Compel Brutality with a creature" { field := ["Bear Cub"], hand := ["Compel Brutality"], theirs := ["Swab Goblin"] }
    [.cast "Compel Brutality", .pick ["mode 0"], .pick ["Bear Cub"], .pick ["Swab Goblin"]] fun r => [yard r "Swab Goblin" == 1, damageOn r "Bear Cub" == [0]],
  p "Compel Brutality with a planeswalker" { field := ["Ajani Resolute"], hand := ["Compel Brutality"], theirs := ["Serra Angel"] }
    [.cast "Compel Brutality", .pick ["mode 1"], .pick ["Ajani Resolute"], .pick ["Serra Angel"]]
    (fun r => [yard r "Serra Angel" == 1, r.counters "Ajani Resolute" .loyalty == 4]) (fix := loyal "Ajani Resolute" 4),
  p "Flourishing Grapple" { field := ["Bear Cub"], hand := ["Flourishing Grapple"], theirs := ["Serra Angel"] }
    [.cast "Flourishing Grapple", .pick ["Serra Angel"], .pick ["Bear Cub"]] fun r => [!r.has "Serra Angel" .flying, damageOn r "Serra Angel" == [2]],
  { p "Flourishing Grapple needs red or white" { field := ["Bear Cub"], hand := ["Flourishing Grapple"], theirs := ["Bear Cub"] } [.cast "Flourishing Grapple"]
      fun r => [inHand r "Flourishing Grapple" == 1] with unfinished := true },
  p "Gardenize counts" { field := ["Gardenize", "Savannah Lions"], hand := ["Stab", "Stab"], theirs := ["Swab Goblin"] }
    [.cast "Stab", .pick ["Savannah Lions"], .resolve, .cast "Stab", .pick ["Swab Goblin"]] fun r => [r.counters "Gardenize" (.named "charge") == 1],
  p "Gardenize makes mana" { field := ["Gardenize"], hand := ["Magnigoth Sentry"], noLands := true } (nextMain ++ [.resolve, .cast "Magnigoth Sentry"])
    (fun r => [onField r "Magnigoth Sentry" == 1]) (fix := withCounters "Gardenize" (.named "charge") 4),
  p "Greenhouse Propagator" { field := ["Greenhouse Propagator"], hand := ["Llanowar Elves"], noLands := true } [.cast "Llanowar Elves"]
    fun r => [onField r "Llanowar Elves" == 1, r.life 0 == 21, r.tapped "Greenhouse Propagator"],
  p "Heartwood Crafter and Soul Tether" { hand := ["Heartwood Crafter"] } [.cast "Heartwood Crafter", .resolve, .cast "Soul Tether"]
    fun r => [onField r "Heartwood" == 1, isType r "Heartwood" .artifact],
  p "Heartwood Crafter's mana and a card in hand" { field := ["Heartwood Crafter", "Forest"], hand := ["Bear Cub"], noLands := true }
    [.cast "Bear Cub", .wait .main2] fun r => [inHand r "Bear Cub" == 1],
  p "Heartwood Crafter's mana and a card in a graveyard" { field := "Heartwood Crafter" :: only ["Forest"] 5, yard := ["Bestial Incursion"], noLands := true }
    [.cast "Bestial Incursion"] fun r => [onField r "Beast" == 1, r.tapped "Heartwood Crafter"],
  p "Hexhaven Invigorator" { field := ["Hexhaven Invigorator"], hand := ["No Admittance"], library := ["Forest", "Swamp", "Plains", "Island"] }
    [.cast "No Admittance", .pick ["Hexhaven Invigorator"], .yes, .pick ["Forest", "Swamp", "Plains"]]
    fun r => [landCount r == 18, tappedLands r == 5, inLibrary r "Island" == 1, r.has "Hexhaven Invigorator" .vigilance],
  p "Hexhaven Invigorator and two sources" { field := ["Hexhaven Invigorator"], library := ["Forest", "Swamp", "Plains", "Island"], theirs := ["Bear Cub", "Swab Goblin"] }
    [.attack ["Hexhaven Invigorator"], .yes, .pick ["Forest", "Swamp", "Plains", "Island"], .wait .main2] (fun r => [landCount r == 19])
    [.block [("Bear Cub", "Hexhaven Invigorator"), ("Swab Goblin", "Hexhaven Invigorator")]],
  p "Hungering Puppetbeast, trample" { hand := ["Hungering Puppetbeast"] }
    [.cast "Hungering Puppetbeast", .resolve, .use "Hungering Puppetbeast", .pick ["Heartwood"], .pick ["trample"]]
    fun r => [r.pt "Hungering Puppetbeast" == some (6, 6), r.has "Hungering Puppetbeast" .trample, onField r "Heartwood" == 0],
  p "Hungering Puppetbeast, hexproof" { field := ["Hungering Puppetbeast", "Feldon's Cane"] }
    [.use "Hungering Puppetbeast", .pick ["Feldon's Cane"], .pick ["hexproof or haste"], .pick ["hexproof"]]
    fun r => [r.has "Hungering Puppetbeast" .hexproof, !r.has "Hungering Puppetbeast" .haste, !r.has "Hungering Puppetbeast" .trample],
  p "Hungering Puppetbeast, haste" { field := ["Hungering Puppetbeast", "Feldon's Cane"] }
    [.use "Hungering Puppetbeast", .pick ["Feldon's Cane"], .pick ["hexproof or haste"], .pick ["haste"]]
    fun r => [r.has "Hungering Puppetbeast" .haste, !r.has "Hungering Puppetbeast" .hexproof],
  p "Hunter's Axe, trample" { field := ["Bear Cub"], hand := ["Hunter's Axe"] }
    [.cast "Hunter's Axe", .resolve, .use "Hunter's Axe", .pick ["Bear Cub"], .resolve, .attack ["Bear Cub"], .pick ["trample"], .wait .endCombat]
    fun r => [r.pt "Bear Cub" == some (4, 2), r.has "Bear Cub" .trample, !r.has "Bear Cub" .deathtouch, r.life 1 == 16, tappedLands r == 3],
  p "Hunter's Axe, deathtouch" { field := ["Bear Cub", "Hunter's Axe"] }
    [.use "Hunter's Axe", .pick ["Bear Cub"], .resolve, .attack ["Bear Cub"], .pick ["deathtouch"], .wait .endCombat]
    fun r => [r.has "Bear Cub" .deathtouch, !r.has "Bear Cub" .trample],
  p "Inspired Tethermage" { field := ["Inspired Tethermage"] } [.use "Inspired Tethermage"] fun r => [r.pt "Inspired Tethermage" == some (4, 3), jaceHas r 2],
  p "Inspired Tethermage and a loyalty cost" { field := ["Inspired Tethermage", "Chandra, Torch of Defiance"] } [.use "Chandra, Torch of Defiance" 1]
    (fun r => [r.pt "Inspired Tethermage" == some (4, 3)]) (fix := loyal "Chandra, Torch of Defiance" 4)]

private def uncommon : List Test := [
  p "Omnipresence" { field := ["Omnipresence", "Bear Cub", "Savannah Lions"], hand := ["Swab Goblin", "Divining Duelist"], noLands := true }
    [.cast "Swab Goblin" 1, .resolve, .cast "Divining Duelist" 1, .pick ["mode 2"]] fun r => [onField r "Swab Goblin" == 1, onField r "Divining Duelist" == 1],
  { p "Omnipresence, too expensive" { field := ["Omnipresence", "Bear Cub", "Savannah Lions"], hand := ["Divining Duelist"], noLands := true }
      [.cast "Divining Duelist" 1] fun r => [inHand r "Divining Duelist" == 1] with unfinished := true },
  p "Puppet Crafting" { field := ["Phyrexian Arena"], hand := ["Puppet Crafting"] } [.cast "Puppet Crafting", .pick ["Phyrexian Arena"]]
    fun r => [r.pt "Phyrexian Arena" == some (5, 5), hasType r "Phyrexian Arena" .construct, isType r "Phyrexian Arena" .enchantment],
  p "Puppet Crafting comes back" { yard := ["Puppet Crafting"] } [.use "Puppet Crafting"] fun r => [inHand r "Puppet Crafting" == 1, tappedLands r == 5],
  p "Restore with Empathy" { hand := ["Restore with Empathy"], yard := ["Serra Angel"] } [.cast "Restore with Empathy", .pick ["Serra Angel"]]
    fun r => [inHand r "Serra Angel" == 1, r.life 0 == 24],
  { p "Restore with Empathy needs a permanent card" { hand := ["Restore with Empathy"], yard := ["Opt"] } [.cast "Restore with Empathy"]
      fun r => [yard r "Opt" == 1] with unfinished := true },
  p "Simulacrum Shaper" { hand := ["Simulacrum Shaper", "Stab"], library := ["Forest"] }
    [.cast "Simulacrum Shaper", .yes, .pick ["Forest"], .resolve, .cast "Stab", .pick ["Simulacrum Shaper"]]
    fun r => [landCount r == 16, tappedLands r == 5, r.handSize 0 == 1, yard r "Simulacrum Shaper" == 1],
  p "Something Worth Saving" { hand := ["Something Worth Saving"], library := ["Opt", "Bear Cub", "Stab", "Forest"] } [.cast "Something Worth Saving", .yes, .pick ["Bear Cub"]]
    fun r => [inHand r "Bear Cub" == 1, (r.game.player 0).graveyard.length == 4, r.life 0 == 21],
  p "Something Worth Saving, nothing taken" { hand := ["Something Worth Saving"], library := ["Opt", "Bear Cub", "Stab", "Forest"] } [.cast "Something Worth Saving", .no]
    fun r => [r.handSize 0 == 0, (r.game.player 0).graveyard.length == 5, r.life 0 == 21],
  p "Sureshot Sower" { hand := ["Sureshot Sower"], theirs := ["Bear Cub", "Serra Angel"] } [.use "Sureshot Sower", .pick ["Serra Angel"]]
    fun r => [yard r "Serra Angel" == 1, yard r "Sureshot Sower" == 1],
  p "Sureshot Sower blocks" { field := ["Sureshot Sower"], theirs := ["Serra Angel"] } [] fun r => [canBlock r "Sureshot Sower" "Serra Angel"],
  p "Tarmogoyf" { field := ["Tarmogoyf"], yard := ["Opt", "Forest", "Bear Cub"], theirYard := ["Bear Cub", "Feldon's Cane"] } []
    fun r => [r.pt "Tarmogoyf" == some (4, 5)],
  p "Tarmogoyf and a kindred card" { field := ["Tarmogoyf"], yard := ["Boggart Mischief"] } [] fun r => [r.pt "Tarmogoyf" == some (2, 3)],
  p "Tethermage's Advantage" { field := ["Bear Cub"], hand := ["Tethermage's Advantage"] } [.cast "Tethermage's Advantage", .pick ["Bear Cub"]]
    (fun r => [r.pt "Bear Cub" == some (4, 4), r.has "Bear Cub" .reach, !r.tapped "Bear Cub"]) (fix := tappedAtFirst "Bear Cub"),
  p "Verdant Kraken" { field := ["Verdant Kraken"] } (nextMain ++ [])
    fun r => [r.count .battlefield "Forest Tentacle" (some 0) == 2, r.pt "Forest Tentacle" == some (3, 3), isType r "Forest Tentacle" .land],
  p "Vinelasher Adept" { field := ["Bear Cub"], hand := ["Vinelasher Adept"] } [.cast "Vinelasher Adept", .pick ["Bear Cub"]]
    fun r => [r.pt "Bear Cub" == some (5, 5), r.has "Vinelasher Adept" .reach],
  p "Vinelasher Adept, cycled" { hand := ["Vinelasher Adept"], library := ["Opt", "Forest"] } [.use "Vinelasher Adept", .pick ["Forest"]]
    fun r => [inHand r "Forest" == 1, yard r "Vinelasher Adept" == 1, tappedLands r == 2],
  p "Wrecking Gecko" { field := ["Wrecking Gecko"] } [.use "Wrecking Gecko"] fun r => [r.pt "Wrecking Gecko" == some (9, 9), r.has "Wrecking Gecko" .trample],
  p "Wrecking Gecko, ward" { field := ["Wrecking Gecko"], theirHand := ["Hero's Downfall"] } []
    (fun r => [yard r "Wrecking Gecko" == 1, tappedLands r 1 == 5]) [.cast "Hero's Downfall", .pick ["Wrecking Gecko"], .yes]]

private def legends : List Test := [
  p "Edgar, Moonlit Sovereign" { field := ["Edgar, Moonlit Sovereign"], theirHand := ["Opt"] } [.wait .endStep, .wait .upkeep]
    (fun r => [r.pt "Edgar, Moonlit Sovereign" == some (6, 6)]) [.cast "Opt"],
  p "Edgar, Moonlit Sovereign after a spell" { field := ["Edgar, Moonlit Sovereign"], hand := ["Opt"] } [.cast "Opt", .resolve, .wait .endStep, .wait .upkeep]
    fun r => [r.pt "Edgar, Moonlit Sovereign" == some (4, 4)],
  p "Edgar, Moonlit Sovereign's pack" { hand := ["Edgar, Moonlit Sovereign"], field := ["Bear Cub", "Savannah Lions"] }
    [.wait .beginCombat, .cast "Edgar, Moonlit Sovereign", .resolve, .use "Edgar, Moonlit Sovereign"]
    (fun r => [r.counters "Bear Cub" .p1p1 == 2, r.pt "Savannah Lions" == some (2, 1), r.pt "Edgar, Moonlit Sovereign" == some (4, 4)]) (fix := withCounters "Bear Cub" .p1p1 1),
  p "Fblthp, Knows the Way" { hand := ["Fblthp, Knows the Way"], library := ["Forest", "Forest", "Swamp", "Island"] }
    [.cast "Fblthp, Knows the Way", .num 2, .pick ["Forest"], .pick ["Swamp"]]
    fun r => [inHand r "Forest" == 1, inHand r "Swamp" == 1, r.handSize 0 == 2, r.pt "Fblthp, Knows the Way" == some (5, 2), tappedLands r == 4],
  p "Fblthp, Knows the Way with two land types" { field := ["Fblthp, Knows the Way", "Forest", "Forest", "Deserted Beach", "Theorist's Sanctum"], noLands := true } []
    fun r => [r.pt "Fblthp, Knows the Way" == some (2, 2)],
  p "Garruk, Curse Breaker draws" { field := ["Garruk, Curse Breaker"], hand := ["Serra Angel", "Bear Cub"] } [.cast "Serra Angel", .resolve, .cast "Bear Cub"]
    (fun r => [r.handSize 0 == 1]) (fix := loyal "Garruk, Curse Breaker" 5),
  p "Garruk, Curse Breaker, +2" { field := ["Garruk, Curse Breaker"], hand := ["Quick Study"] }
    [.cast "Quick Study", .resolve, .use "Garruk, Curse Breaker" 0, .pick ["Plains", "Island"]] (fun r => [tappedLands r == 1]) (fix := loyal "Garruk, Curse Breaker" 5),
  p "Garruk, Curse Breaker, −3" { field := ["Garruk, Curse Breaker"] } [.use "Garruk, Curse Breaker" 1]
    (fun r => [r.pt "Beast" == some (4, 4), r.handSize 0 == 1, r.counters "Garruk, Curse Breaker" .loyalty == 2]) (fix := loyal "Garruk, Curse Breaker" 5),
  p "Garruk, Curse Breaker, −4" { field := ["Garruk, Curse Breaker", "Bear Cub", "Savannah Lions", "Swab Goblin"] }
    [.use "Garruk, Curse Breaker" 2, .resolve, .attack ["Bear Cub", "Savannah Lions"], .wait .endCombat]
    (fun r => [r.life 1 == 12, r.pt "Bear Cub" == some (4, 4), r.has "Savannah Lions" .trample, r.pt "Swab Goblin" == some (2, 2)])
    (fix := loyal "Garruk, Curse Breaker" 5),
  p "Ghalta the Unstoppable" { field := ["Serra Angel"], hand := ["Ghalta the Unstoppable"], theirs := ["Bear Cub"] } [.cast "Ghalta the Unstoppable"]
    fun r => [tappedLands r == 5, r.has "Serra Angel" .trample, r.has "Ghalta the Unstoppable" .trample, !r.has "Bear Cub" .trample],
  p "Jiang Yanggu, Never Alone" { hand := ["Jiang Yanggu, Never Alone"] }
    ([.cast "Jiang Yanggu, Never Alone", .resolve] ++ nextMain ++ [.attack ["Mowu", "Jiang Yanggu, Never Alone"], .wait .endStep, .wait .upkeep])
    fun r => [r.pt "Mowu" == some (3, 3), !r.tapped "Mowu", r.tapped "Jiang Yanggu, Never Alone", r.life 1 == 15],
  p "Loot, the Nexus" { field := ["Loot, the Nexus", "Bear Cub", "Serra Angel"], hand := ["Swab Goblin"], noLands := true } [.cast "Swab Goblin"]
    fun r => [onField r "Swab Goblin" == 1, r.tapped "Loot, the Nexus"],
  p "Loot, the Nexus with one power" { field := ["Loot, the Nexus", "Bear Cub"], hand := ["Swab Goblin"], noLands := true } [.cast "Swab Goblin", .wait .main2]
    fun r => [inHand r "Swab Goblin" == 1],
  p "Marwyn, the Preserver" { field := ["Marwyn, the Preserver"], yard := ["Forest", "Opt"] } [.use "Marwyn, the Preserver", .pick ["Forest"]]
    fun r => [r.has "Plains" .hexproof, !r.has "Marwyn, the Preserver" .hexproof, inHand r "Forest" == 1],
  p "Pia, Aether Ascetic" { hand := ["Pia, Aether Ascetic", "Opt"], library := ["Bear Cub", "Phyrexian Arena"] }
    [.cast "Pia, Aether Ascetic", .yes, .pick ["Phyrexian Arena"]] fun r => [yard r "Opt" == 1, inHand r "Phyrexian Arena" == 1],
  p "Pia, Aether Ascetic keeps the card" { hand := ["Pia, Aether Ascetic", "Opt"], library := ["Phyrexian Arena"] } [.cast "Pia, Aether Ascetic", .no]
    fun r => [inHand r "Opt" == 1, r.handSize 0 == 1],
  p "Ruric Thar, Magecrusher" { hand := ["Ruric Thar, Magecrusher"], theirHand := ["Essence Scatter"] } [.cast "Ruric Thar, Magecrusher"]
    (fun r => [r.has "Ruric Thar, Magecrusher" .hexproof, r.has "Ruric Thar, Magecrusher" .reach, r.has "Ruric Thar, Magecrusher" .trample, yard r "Essence Scatter" == 1])
    [.cast "Essence Scatter", .pick ["Ruric Thar, Magecrusher"]],
  p "Ruric Thar, Magecrusher has fought" { field := ["Ruric Thar, Magecrusher"] } ([.attack ["Ruric Thar, Magecrusher"], .wait .main2] ++ nextMain)
    fun r => [r.life 1 == 13, !r.has "Ruric Thar, Magecrusher" .hexproof, !r.tapped "Ruric Thar, Magecrusher"],
  p "Titanbones, Towering Heart" { field := ["Titanbones, Towering Heart", "Bear Cub"], hand := ["Moment of Triumph"] } [.cast "Moment of Triumph", .pick ["Bear Cub"]]
    fun r => [r.pt "Titanbones, Towering Heart" == some (6, 5), r.has "Titanbones, Towering Heart" .reach],
  p "Titanbones, Towering Heart is discarded" { field := ["Hallway Heckler", "Titanbones, Towering Heart"], hand := ["Titanbones, Towering Heart", "Opt"] }
    [.use "Hallway Heckler", .pick ["Titanbones, Towering Heart"]] fun r => [r.life 0 == 23, r.pt "Titanbones, Towering Heart" == some (6, 5)],
  p "Titanbones, Towering Heart and another discarded card" { field := ["Hallway Heckler", "Titanbones, Towering Heart"], hand := ["Opt"], yard := ["Titanbones, Towering Heart"] }
    [.use "Hallway Heckler", .pick ["Opt"]] fun r => [r.life 0 == 20],
  p "Way of the Paradox" { hand := ["Way of the Paradox", "Forest", "Swamp"] } [.cast "Way of the Paradox", .resolve, .use "Jace" 0, .resolve, .play "Forest", .play "Swamp"]
    fun r => [jaceHas r 4, r.life 0 == 21, landCount r == 17],
  p "Way of the Wildspeaker" { hand := ["Way of the Wildspeaker"] } [.cast "Way of the Wildspeaker", .resolve, .use "Jace" 2]
    fun r => [jaceHas r 3, r.pt "Beast" == some (4, 4), r.has "Beast" .trample],
  p "Yoshimaru, Scrappy Stray" { field := ["Bear Cub"], hand := ["Yoshimaru, Scrappy Stray"], theirs := ["Swab Goblin"] }
    [.cast "Yoshimaru, Scrappy Stray", .pick ["Bear Cub"], .pick ["Swab Goblin"]] fun r => [yard r "Bear Cub" == 1, yard r "Swab Goblin" == 1],
  p "Yoshimaru, Scrappy Stray, no fight" { field := ["Bear Cub"], hand := ["Yoshimaru, Scrappy Stray"], theirs := ["Serra Angel"] }
    [.cast "Yoshimaru, Scrappy Stray", .pick ["Bear Cub"], .pick [], .resolve, .use "Yoshimaru, Scrappy Stray", .pick ["Bear Cub"]]
    fun r => [r.pt "Bear Cub" == some (3, 3), r.asked.length == 3]]

/-- What the official rulings say about these cards. -/
private def rulings : List Test := [
  p "Ruling: Compel Brutality and a planeswalker that's gone" { field := ["Ajani Resolute"], hand := ["Compel Brutality"], theirs := ["Serra Angel"], theirHand := ["Hero's Downfall"] }
    [.cast "Compel Brutality", .pick ["mode 1"], .pick ["Ajani Resolute"], .pick ["Serra Angel"]]
    (fun r => [yard r "Ajani Resolute" == 1, damageOn r "Serra Angel" == [0]]) [.cast "Hero's Downfall", .pick ["Ajani Resolute"]] (loyal "Ajani Resolute" 4),
  -- its last ability uses the counters it had when it left
  p "Ruling: Gardenize leaves" { field := ["Gardenize", "Plains", "Plains"], hand := ["Disenchant", "Magnigoth Sentry"], noLands := true }
    (nextMain ++ [.cast "Disenchant", .pick ["Gardenize"], .resolve, .cast "Magnigoth Sentry"])
    (fun r => [yard r "Gardenize" == 1, onField r "Magnigoth Sentry" == 1]) (fix := withCounters "Gardenize" (.named "charge") 4),
  p "Ruling: Omnipresence and X" { field := ["Omnipresence", "Bear Cub", "Savannah Lions"], hand := ["Fblthp, Knows the Way"], library := ["Forest", "Swamp"], noLands := true }
    [.cast "Fblthp, Knows the Way" 1] fun r => [inLibrary r "Forest" == 1, r.handSize 0 == 0, yard r "Fblthp, Knows the Way" == 0, r.asked.isEmpty],
  p "Ruling: Omnipresence and additional costs" { field := ["Omnipresence", "Bear Cub", "Savannah Lions"], hand := ["Silence the Echo"], theirs := ["Serra Angel"] }
    [.cast "Silence the Echo" 1, .pick ["mode 1"], .pick ["Serra Angel"]] fun r => [yard r "Serra Angel" == 1, tappedLands r == 3],
  -- the instant is in the graveyard before anyone looks at the toughness
  p "Ruling: Tarmogoyf survives with a new card type" { field := ["Tarmogoyf"], yard := ["Forest"], hand := ["Stab"] } [.cast "Stab", .pick ["Tarmogoyf"]]
    fun r => [r.pt "Tarmogoyf" == some (0, 1), onField r "Tarmogoyf" == 1],
  p "Ruling: Tarmogoyf counts types, not cards" { field := ["Tarmogoyf"], yard := ["Keeper of the Quiet Hour", "Living Library", "Afterthought Sentry"] } []
    fun r => [r.pt "Tarmogoyf" == some (2, 3)],
  -- Forest is a land type here, without the basic supertype
  p "Ruling: Verdant Kraken's lands are Forests but not basic" { field := ["Verdant Kraken", "Koth of the Homestead"], yard := ["Forest"], hand := ["Marwyn, the Preserver"] } nextMain
    fun r => [r.life 0 == 22, onField r "Forest Tentacle" == 2, (r.named .battlefield "Forest Tentacle").all fun o => !((r.game.env.chars o).supertypes.contains .basic)],
  p "Ruling: Ghalta the Unstoppable always costs one green" { field := ["Emrakul, the Exigent Doom", "Forest"], hand := ["Ghalta the Unstoppable"], noLands := true }
    [.cast "Ghalta the Unstoppable"] fun r => [onField r "Ghalta the Unstoppable" == 1],
  p "Ruling: Titanbones, Towering Heart and two creatures with lifelink" { field := ["Titanbones, Towering Heart", "Healer's Hawk", "Healer's Hawk"] }
    [.attack ["Healer's Hawk", "Healer's Hawk"], .wait .main2] fun r => [r.pt "Titanbones, Towering Heart" == some (8, 7)]]

def green : List Test := common ++ uncommon ++ legends ++ rulings

end MTG.Test.FRA
