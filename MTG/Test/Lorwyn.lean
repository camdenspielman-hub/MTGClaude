import MTG.Test.MoreCards

/-!
# Scenarios for Lorwyn Eclipsed: white cards

As in `MTG.Test.MoreCards`, each card gets a short scenario, and what it expects was taken from the
card's printed text and the official rulings.
-/

namespace MTG.Test
open MTG.Cards

/-- Every permanent with this name starts tapped. -/
def tappedAtFirst (n : String) (g : Game) : Game :=
  g.battlefield.foldl (init := g) fun g o =>
    if (g.obj o).card.name == n then g.modifyObj o fun ob => { ob with tapped := true } else g

/-- Every double-faced permanent with this name starts with its back face up. -/
def turned (n : String) (g : Game) : Game :=
  g.battlefield.foldl (init := g) fun g o =>
    if (g.obj o).card.name == n then g.modifyObj o fun ob => { ob with back := true } else g

/-- Your next first main phase. -/
def nextMain : List Say := [.wait .endStep, .wait .main1 true]

def hasType (r : Result) (n : String) (t : CreatureType) : Bool :=
  (r.named .battlefield n).any fun o => (r.game.env.chars o).hasSubtype (.creature t)

private def white : List Test := [
  p "Changeling Wayfinder" { hand := ["Changeling Wayfinder"], library := ["Opt", "Forest"] }
    [.cast "Changeling Wayfinder", .yes, .pick ["Forest"]] fun r => [inHand r "Forest" == 1, hasType r "Changeling Wayfinder" .goblin],
  p "Rooftop Percher" { hand := ["Rooftop Percher"], yard := ["Opt"], theirYard := ["Bear Cub"] }
    [.cast "Rooftop Percher", .pick ["Opt", "Bear Cub"]] fun r => [exiled r "Opt" == 1, exiled r "Bear Cub" == 1, r.life 0 == 23],
  p "Rooftop Percher without targets" { hand := ["Rooftop Percher"] } [.cast "Rooftop Percher"] fun r => [r.life 0 == 23],
  p "Adept Watershaper" { field := ["Adept Watershaper", "Bear Cub"] } [.attack ["Bear Cub", "Adept Watershaper"], .wait .main2]
    fun r => [r.has "Bear Cub" .indestructible, !r.has "Adept Watershaper" .indestructible],
  p "Ajani, Outland Chaperone, +1" { field := ["Ajani, Outland Chaperone"] } [.use "Ajani, Outland Chaperone" 0]
    (fun r => [r.pt "Kithkin" == some (1, 1), r.counters "Ajani, Outland Chaperone" .loyalty == 4])
    (fix := withCounters "Ajani, Outland Chaperone" .loyalty 3),
  p "Ajani, Outland Chaperone, −2" { field := ["Ajani, Outland Chaperone"], theirs := ["Serra Angel", "Bear Cub"] }
    [.use "Ajani, Outland Chaperone" 1, .pick ["Serra Angel"]]
    (fun r => [yard r "Serra Angel" == 1, r.counters "Ajani, Outland Chaperone" .loyalty == 1])
    (fix := tappedAtFirst "Serra Angel" ∘ withCounters "Ajani, Outland Chaperone" .loyalty 3),
  p "Ajani, Outland Chaperone, −8" { field := ["Ajani, Outland Chaperone"], life := 3, library := ["Bear Cub", "Serra Angel", "Savannah Lions", "Swab Goblin"] }
    [.use "Ajani, Outland Chaperone" 1, .pick ["Bear Cub", "Serra Angel", "Savannah Lions", "Swab Goblin"]]
    (fun r => [onField r "Bear Cub" == 1, onField r "Savannah Lions" == 1, inLibrary r "Serra Angel" == 1, inLibrary r "Swab Goblin" == 1,
      yard r "Ajani, Outland Chaperone" == 1])
    (fix := withCounters "Ajani, Outland Chaperone" .loyalty 8),
  p "Appeal to Eirdu" { field := ["Plains", "Plains", "Bear Cub", "Serra Angel"], hand := ["Appeal to Eirdu"], noLands := true }
    [.cast "Appeal to Eirdu", .pick ["Bear Cub", "Serra Angel"], .pick ["Bear Cub", "Serra Angel"]]
    fun r => [r.pt "Bear Cub" == some (4, 3), r.pt "Serra Angel" == some (6, 5), r.tapped "Bear Cub" && r.tapped "Serra Angel"],
  p "Bark of Doran" { field := ["Bark of Doran", "Serra Angel"] }
    [.use "Bark of Doran", .pick ["Serra Angel"], .resolve, .attack ["Serra Angel"], .wait .endCombat]
    fun r => [r.pt "Serra Angel" == some (4, 5), r.life 1 == 15],
  p "Bark of Doran on a creature with equal power and toughness" { field := ["Bark of Doran", "Savannah Lions"] }
    [.use "Bark of Doran", .pick ["Savannah Lions"], .resolve, .attack ["Savannah Lions"], .wait .endCombat]
    fun r => [r.pt "Savannah Lions" == some (2, 2), r.life 1 == 18],
  p "Brigid, Clachan's Heart" { hand := ["Brigid, Clachan's Heart"] } ([.cast "Brigid, Clachan's Heart"] ++ nextMain ++ [.yes])
    fun r => [onField r "Brigid, Doun's Mind" == 1, onField r "Kithkin" == 1],
  p "Brigid turns twice" { field := ["Brigid, Clachan's Heart"] } (nextMain ++ [.yes] ++ nextMain ++ [.yes])
    fun r => [onField r "Brigid, Clachan's Heart" == 1, onField r "Kithkin" == 1],
  p "Brigid, Doun's Mind" { field := ["Brigid, Clachan's Heart", "Bear Cub", "Bear Cub", "Serra Angel"], hand := ["Adept Watershaper"], noLands := true }
    [.cast "Adept Watershaper"] (fun r => [onField r "Adept Watershaper" == 1, r.tapped "Brigid, Doun's Mind"]) (fix := turned "Brigid, Clachan's Heart"),
  p "Burdened Stoneback" { field := ["Bear Cub"], hand := ["Burdened Stoneback"] }
    [.cast "Burdened Stoneback", .resolve, .use "Burdened Stoneback", .pick ["Bear Cub"]]
    fun r => [r.pt "Burdened Stoneback" == some (3, 3), r.has "Bear Cub" .indestructible],
  p "Champion of the Clachan" { field := ["Timid Shieldbearer"], hand := ["Champion of the Clachan", "Goldmeadow Nomad"] }
    [.cast "Champion of the Clachan", .pick ["Goldmeadow Nomad"]]
    fun r => [exiled r "Goldmeadow Nomad" == 1, r.pt "Timid Shieldbearer" == some (3, 3), r.pt "Champion of the Clachan" == some (4, 5)],
  p "Champion of the Clachan leaves" { hand := ["Champion of the Clachan", "Goldmeadow Nomad", "Hero's Downfall"] }
    [.cast "Champion of the Clachan", .pick ["Goldmeadow Nomad"], .resolve, .cast "Hero's Downfall", .pick ["Champion of the Clachan"]]
    fun r => [inHand r "Goldmeadow Nomad" == 1, exiled r "Goldmeadow Nomad" == 0],
  p "Champion of the Clachan exiles a permanent" { field := ["Timid Shieldbearer"], hand := ["Champion of the Clachan"] }
    [.cast "Champion of the Clachan", .pick ["Timid Shieldbearer"]]
    fun r => [exiled r "Timid Shieldbearer" == 1, onField r "Champion of the Clachan" == 1],
  p "Clachan Festival" { hand := ["Clachan Festival"] } [.cast "Clachan Festival", .resolve, .use "Clachan Festival"] fun r => [onField r "Kithkin" == 3],
  p "Crib Swap" { hand := ["Crib Swap"], theirs := ["Bear Cub"] } [.cast "Crib Swap", .pick ["Bear Cub"]]
    fun r => [exiled r "Bear Cub" == 1, r.count .battlefield "Shapeshifter" (some 1) == 1, hasType r "Shapeshifter" .goblin],
  p "Curious Colossus" { field := ["Bear Cub"], hand := ["Curious Colossus"], theirs := ["Serra Angel", "Swab Goblin"] }
    [.cast "Curious Colossus", .pick ["player 1"]]
    fun r => [r.pt "Serra Angel" == some (1, 1), !r.has "Serra Angel" .flying, hasType r "Serra Angel" .coward, hasType r "Serra Angel" .angel,
      r.pt "Swab Goblin" == some (1, 1), r.pt "Bear Cub" == some (2, 2)],
  p "Eirdu, Carrier of Dawn" { field := ["Eirdu, Carrier of Dawn", "Bear Cub", "Bear Cub", "Plains", "Plains"], hand := ["Serra Angel"], noLands := true }
    [.cast "Serra Angel", .pick ["Eirdu, Carrier of Dawn", "Bear Cub", "Bear Cub"]] fun r => [onField r "Serra Angel" == 1, r.tapped "Bear Cub"],
  p "Eirdu turns" { field := ["Eirdu, Carrier of Dawn"] } (nextMain ++ [.yes]) fun r => [onField r "Isilu, Carrier of Twilight" == 1],
  p "Isilu, Carrier of Twilight" { field := ["Eirdu, Carrier of Dawn", "Bear Cub"], hand := ["Hero's Downfall"] }
    [.cast "Hero's Downfall", .pick ["Bear Cub"]] (fun r => [r.pt "Bear Cub" == some (1, 1)]) (fix := turned "Eirdu, Carrier of Dawn"),
  p "Encumbered Reejerey" { field := ["Encumbered Reejerey"] } [.attack ["Encumbered Reejerey"], .wait .endCombat]
    (fun r => [r.counters "Encumbered Reejerey" .m1m1 == 2, r.life 1 == 17]) (fix := withCounters "Encumbered Reejerey" .m1m1 3),
  p "Evershrike's Gift" { field := ["Bear Cub"], hand := ["Evershrike's Gift"] } [.cast "Evershrike's Gift", .pick ["Bear Cub"]]
    fun r => [r.pt "Bear Cub" == some (3, 2), r.has "Bear Cub" .flying],
  p "Evershrike's Gift comes back" { field := ["Serra Angel", "Bear Cub"], yard := ["Evershrike's Gift"] } [.use "Evershrike's Gift", .pick ["Serra Angel"]]
    fun r => [inHand r "Evershrike's Gift" == 1, r.pt "Serra Angel" == some (2, 2)],
  p "Flock Impostor" { field := ["Bear Cub"], hand := ["Flock Impostor"] } [.cast "Flock Impostor", .pick ["Bear Cub"]]
    fun r => [inHand r "Bear Cub" == 1, onField r "Flock Impostor" == 1],
  p "Gallant Fowlknight" { field := ["Goldmeadow Nomad", "Bear Cub"], hand := ["Gallant Fowlknight"] } [.cast "Gallant Fowlknight"]
    fun r => [r.pt "Goldmeadow Nomad" == some (2, 2), r.has "Goldmeadow Nomad" .firstStrike, r.pt "Bear Cub" == some (3, 2), !r.has "Bear Cub" .firstStrike,
      r.pt "Gallant Fowlknight" == some (4, 4)],
  p "Goldmeadow Nomad" { yard := ["Goldmeadow Nomad"] } [.use "Goldmeadow Nomad"] fun r => [onField r "Kithkin" == 1, exiled r "Goldmeadow Nomad" == 1],
  p "Keep Out, damage" { hand := ["Keep Out"], theirs := ["Serra Angel"] } [.cast "Keep Out", .pick ["mode 0"], .pick ["Serra Angel"]]
    (fun r => [yard r "Serra Angel" == 1]) (fix := tappedAtFirst "Serra Angel"),
  p "Keep Out, enchantment" { hand := ["Keep Out"], theirs := ["Serra Angel", "Phyrexian Arena"] } [.cast "Keep Out", .pick ["Phyrexian Arena"]]
    fun r => [yard r "Phyrexian Arena" == 1],
  p "Kinbinding" { field := ["Kinbinding", "Bear Cub"] } [.wait .main2] fun r => [r.pt "Kithkin" == some (2, 2), r.pt "Bear Cub" == some (3, 3)],
  p "Kinbinding on the next turn" { field := ["Kinbinding", "Bear Cub"] } [.wait .endStep, .wait .upkeep] fun r => [r.pt "Bear Cub" == some (2, 2)],
  p "Kinsbaile Aspirant beholds" { hand := ["Kinsbaile Aspirant", "Goldmeadow Nomad"] }
    [.cast "Kinsbaile Aspirant", .pick ["mode 0"], .pick ["Goldmeadow Nomad"], .resolve, .cast "Goldmeadow Nomad"]
    fun r => [r.pt "Kinsbaile Aspirant" == some (3, 2), tappedLands r == 2],
  p "Kinsbaile Aspirant pays" { hand := ["Kinsbaile Aspirant", "Goldmeadow Nomad"] } [.cast "Kinsbaile Aspirant", .pick ["mode 1"]]
    fun r => [onField r "Kinsbaile Aspirant" == 1, tappedLands r == 3],
  p "Kinscaer Sentry" { field := ["Kinscaer Sentry"], hand := ["Savannah Lions", "Bear Cub"] }
    [.attack ["Kinscaer Sentry"], .pick ["Savannah Lions", "Bear Cub"], .wait .endCombat]
    fun r => [r.life 1 == 16, r.life 0 == 22, r.tapped "Savannah Lions", inHand r "Bear Cub" == 1],
  p "Kithkeeper" { field := ["Bear Cub", "Serra Angel"], hand := ["Kithkeeper"] }
    [.cast "Kithkeeper", .resolve, .use "Kithkeeper", .pick ["Bear Cub", "Serra Angel", "Kithkin"]]
    fun r => [onField r "Kithkin" == 2, r.pt "Kithkeeper" == some (6, 3), r.has "Kithkeeper" .flying],
  p "Liminal Hold" { hand := ["Liminal Hold"], theirs := ["Serra Angel"] } [.cast "Liminal Hold", .pick ["Serra Angel"]]
    fun r => [exiled r "Serra Angel" == 1, r.life 0 == 22],
  p "Liminal Hold leaves" { hand := ["Liminal Hold", "Disenchant"], theirs := ["Serra Angel"] }
    [.cast "Liminal Hold", .pick ["Serra Angel"], .resolve, .cast "Disenchant", .pick ["Liminal Hold"]] fun r => [onField r "Serra Angel" == 1],
  p "Meanders Guide" { field := ["Meanders Guide", "Adept Watershaper"], yard := ["Bear Cub", "Serra Angel"] }
    [.attack ["Meanders Guide"], .yes, .pick ["Adept Watershaper"], .pick ["Bear Cub"], .wait .endCombat] fun r => [onField r "Bear Cub" == 1, r.tapped "Adept Watershaper"],
  p "Moonlit Lamenter" { hand := ["Moonlit Lamenter"] } [.cast "Moonlit Lamenter", .resolve, .use "Moonlit Lamenter"]
    fun r => [r.pt "Moonlit Lamenter" == some (2, 5), r.handSize 0 == 1],
  p "Morningtide's Light" { field := ["Bear Cub"], hand := ["Morningtide's Light"], theirs := ["Serra Angel", "Swab Goblin"] }
    [.cast "Morningtide's Light", .pick ["Bear Cub", "Serra Angel"], .wait .endStep, .wait .draw, .wait .endCombat]
    (fun r => [r.life 0 == 20, r.tapped "Bear Cub", onField r "Serra Angel" == 1, r.tapped "Swab Goblin", exiled r "Morningtide's Light" == 1])
    [.wait .main1 true, .attack ["Swab Goblin"], .wait .endCombat],
  p "Personify" { field := ["Bear Cub"], hand := ["Personify"] } [.cast "Personify", .pick ["Bear Cub"]]
    (fun r => [r.pt "Bear Cub" == some (2, 2), onField r "Shapeshifter" == 1]) (fix := withCounters "Bear Cub" .p1p1 2),
  p "Protective Response" { field := ["Bear Cub"], hand := ["Protective Response"], theirs := ["Serra Angel"] }
    [.attack ["Bear Cub"], .wait .declareBlockers, .cast "Protective Response", .pick ["Serra Angel"]] (fun r => [yard r "Serra Angel" == 1, onField r "Bear Cub" == 1])
    [.block [("Serra Angel", "Bear Cub")]],
  p "Pyrrhic Strike" { field := ["Adept Watershaper"], hand := ["Pyrrhic Strike"], theirs := ["Serra Angel", "Phyrexian Arena"] }
    [.cast "Pyrrhic Strike", .no, .pick ["mode 1"], .pick ["Serra Angel"]] fun r => [yard r "Serra Angel" == 1, onField r "Phyrexian Arena" == 1],
  p "Pyrrhic Strike with blight" { field := ["Adept Watershaper"], hand := ["Pyrrhic Strike"], theirs := ["Serra Angel", "Phyrexian Arena"] }
    [.cast "Pyrrhic Strike", .yes, .pick ["Phyrexian Arena"], .pick ["Serra Angel"]]
    fun r => [yard r "Serra Angel" == 1, yard r "Phyrexian Arena" == 1, r.pt "Adept Watershaper" == some (1, 2)],
  p "Reluctant Dounguard" { field := ["Reluctant Dounguard"], hand := ["Bear Cub"] } [.cast "Bear Cub"]
    (fun r => [r.pt "Reluctant Dounguard" == some (3, 3)]) (fix := withCounters "Reluctant Dounguard" .m1m1 2),
  p "Rhys, the Evermore" { field := ["Bear Cub"], hand := ["Rhys, the Evermore", "Hero's Downfall"] }
    [.cast "Rhys, the Evermore", .pick ["Bear Cub"], .resolve, .cast "Hero's Downfall", .pick ["Bear Cub"]] fun r => [r.pt "Bear Cub" == some (1, 1)],
  p "Rhys removes counters" { field := ["Rhys, the Evermore", "Bear Cub"] } [.use "Rhys, the Evermore", .pick ["Bear Cub"], .num 2]
    (fun r => [r.counters "Bear Cub" .p1p1 == 1]) (fix := withCounters "Bear Cub" .p1p1 3),
  p "Riverguard's Reflexes" { field := ["Bear Cub"], hand := ["Riverguard's Reflexes"] } [.cast "Riverguard's Reflexes", .pick ["Bear Cub"]]
    (fun r => [r.pt "Bear Cub" == some (4, 4), r.has "Bear Cub" .firstStrike, !r.tapped "Bear Cub"]) (fix := tappedAtFirst "Bear Cub"),
  p "Shore Lurker" { hand := ["Shore Lurker"], library := ["Opt"] } [.cast "Shore Lurker", .pick ["Opt"]] fun r => [yard r "Opt" == 1],
  p "Slumbering Walker" { field := ["Slumbering Walker"], yard := ["Bear Cub", "Serra Angel"] } [.wait .endStep, .yes, .pick ["Bear Cub"]]
    (fun r => [onField r "Bear Cub" == 1, r.pt "Slumbering Walker" == some (3, 6)]) (fix := withCounters "Slumbering Walker" .m1m1 2),
  p "Spiral into Solitude" { field := ["Bear Cub"], hand := ["Spiral into Solitude"], theirs := ["Serra Angel"] }
    [.cast "Spiral into Solitude", .pick ["Serra Angel"], .resolve, .use "Spiral into Solitude", .pick ["Bear Cub"]]
    fun r => [exiled r "Serra Angel" == 1, r.pt "Bear Cub" == some (1, 1), yard r "Spiral into Solitude" == 1],
  p "Sun-Dappled Celebrant" { field := ["Plains", "Plains", "Plains", "Plains", "Bear Cub", "Bear Cub"], hand := ["Sun-Dappled Celebrant"], noLands := true }
    [.cast "Sun-Dappled Celebrant", .pick ["Bear Cub", "Bear Cub"]] fun r => [r.pt "Sun-Dappled Celebrant" == some (5, 6)],
  p "Thoughtweft Imbuer" { field := ["Thoughtweft Imbuer", "Goldmeadow Nomad", "Bear Cub"] } [.attack ["Bear Cub"], .wait .endCombat]
    fun r => [r.pt "Bear Cub" == some (4, 4), r.life 1 == 16],
  p "Timid Shieldbearer" { field := ["Timid Shieldbearer", "Bear Cub"] } [.use "Timid Shieldbearer"]
    fun r => [r.pt "Timid Shieldbearer" == some (3, 3), r.pt "Bear Cub" == some (3, 3)],
  p "Tributary Vaulter" { field := ["Tributary Vaulter", "Adept Watershaper"] } [.attack ["Tributary Vaulter"], .pick ["Adept Watershaper"], .wait .endCombat]
    fun r => [r.pt "Adept Watershaper" == some (5, 4)],
  p "Wanderbrine Preacher" { field := ["Wanderbrine Preacher"] } [.attack ["Wanderbrine Preacher"], .wait .endCombat] fun r => [r.life 0 == 22],
  p "Wanderbrine Trapper" { field := ["Wanderbrine Trapper", "Bear Cub"], theirs := ["Serra Angel"] }
    [.use "Wanderbrine Trapper", .pick ["Serra Angel"], .pick ["Bear Cub"]] fun r => [r.tapped "Serra Angel", r.tapped "Bear Cub", r.tapped "Wanderbrine Trapper"],
  p "Winnowing" { field := ["Goldmeadow Nomad", "Timid Shieldbearer", "Bear Cub"], hand := ["Winnowing"], theirs := ["Serra Angel", "Swab Goblin", "Changeling Wayfinder"] }
    [.cast "Winnowing", .pick [], .pick ["Goldmeadow Nomad"], .pick ["Swab Goblin"]]
    fun r => [onField r "Goldmeadow Nomad" == 1, onField r "Timid Shieldbearer" == 1, yard r "Bear Cub" == 1, yard r "Serra Angel" == 1,
      onField r "Swab Goblin" == 1, onField r "Changeling Wayfinder" == 1] ]

def lorwynTests : List Test := white

end MTG.Test
