import MTG.Test.Rules

/-!
# Scenarios for individual cards

Cards whose text does something unusual, each checked against what the text says should happen.
-/

namespace MTG.Test
open MTG.Cards

def inHand (r : Result) (n : String) (p : PlayerId := 0) : Nat := r.count .hand n (some p)
def yard (r : Result) (n : String) : Nat := r.count .graveyard n
def onField (r : Result) (n : String) : Nat := r.count .battlefield n
def exiled (r : Result) (n : String) : Nat := r.count .exile n

/-- Put counters on every permanent with this name before the scenario starts. -/
def withCounters (n : String) (k : CounterKind) (count : Nat) (g : Game) : Game :=
  g.battlefield.foldl (init := g) fun g o =>
    if (g.obj o).card.name == n then g.modifyObj o fun ob => { ob with counters := [(k, count)] } else g

/-- A scenario whose starting position is adjusted first. -/
def tt (name : String) (sides : List Side) (fix : Game → Game) (script : List (List Say))
    (checks : Result → List (String × Bool)) : Test :=
  { name, start := fun _ => fix (position sides), script, checks }

def whiteTests : List Test := [
  t "Arahbo" [{ field := c "Arahbo, the First Fang" :: rainbow, hand := [c "Helpful Hunter"] }, {}]
    [[.cast "Helpful Hunter"]]
    fun r => [("token", onField r "Cat" == 1), ("bigger", r.pt "Cat" == some (2, 2)), ("drew", r.handSize 0 == 1),
      ("not itself", r.pt "Arahbo, the First Fang" == some (2, 2))],
  t "Cat Collector triggers once a turn" [{ field := c "Cat Collector" :: rainbow, hand := [c "Moment of Triumph", c "Moment of Triumph"] }, {}]
    [[.cast "Moment of Triumph", .pick ["Cat Collector"], .resolve, .cast "Moment of Triumph", .pick ["Cat Collector"]]]
    fun r => [("life", r.life 0 == 24), ("one cat", onField r "Cat" == 1)],
  t "Celestial Armor" [{ field := c "Bear Cub" :: rainbow, hand := [c "Celestial Armor"] }, {}]
    [[.cast "Celestial Armor", .pick ["Bear Cub"]]]
    fun r => [("4/2", r.pt "Bear Cub" == some (4, 2)), ("flying", r.has "Bear Cub" .flying), ("hexproof", r.has "Bear Cub" .hexproof)],
  t "Claws Out: affinity" [{ field := lands 2 plains ++ lands 4 (c "Savannah Lions"), hand := [c "Claws Out"] }, {}]
    [[.cast "Claws Out"]] fun r => [("4/3", r.pt "Savannah Lions" == some (4, 3))],
  t "Crystal Barricade prevents noncombat damage" [{ field := [c "Crystal Barricade", c "Bear Cub"] ++ rainbow, hand := [c "Slagstorm"] }, { field := [c "Swab Goblin"] }]
    [[.cast "Slagstorm", .pick ["mode 0"]]]
    fun r => [("bear lives", onField r "Bear Cub" == 1), ("goblin died", yard r "Swab Goblin" == 1), ("barricade lives", onField r "Crystal Barricade" == 1)],
  t "Divine Resilience, kicked" [{ field := [c "Bear Cub", c "Swab Goblin", c "Savannah Lions"] ++ rainbow, hand := [c "Divine Resilience"] }, {}]
    [[.cast "Divine Resilience", .yes, .pick ["Bear Cub", "Swab Goblin"]]]
    fun r => [("both", r.has "Bear Cub" .indestructible && r.has "Swab Goblin" .indestructible), ("not the third", !r.has "Savannah Lions" .indestructible)],
  t "Fleeting Flight prevents combat damage" [{ field := c "Bear Cub" :: rainbow, hand := [c "Fleeting Flight"] }, { field := [c "Swab Goblin"] }]
    [[.attack ["Bear Cub"], .wait .declareBlockers, .cast "Fleeting Flight", .pick ["Bear Cub"], .wait .endCombat], [.block [("Swab Goblin", "Bear Cub")]]]
    fun r => [("goblin died", yard r "Swab Goblin" == 1), ("3/3", r.pt "Bear Cub" == some (3, 3)),
      ("no damage", (r.named .battlefield "Bear Cub").any fun o => (r.game.obj o).damage == 0)],
  t "Hare Apparent" [{ field := [c "Hare Apparent", c "Hare Apparent"] ++ rainbow, hand := [c "Hare Apparent"] }, {}]
    [[.cast "Hare Apparent"]] fun r => [("two rabbits", onField r "Rabbit" == 2)],
  t "Herald of Eternal Dawn: you can't lose" [{ field := [c "Herald of Eternal Dawn"], life := 0 }, {}]
    [[.wait .main2]] fun r => [("still playing", r.game.outcome.isNone)],
  t "Luminous Rebuke costs less for a tapped creature" [{ field := [c "Bear Cub", c "Plains", c "Plains"], hand := [c "Luminous Rebuke"] }, {}]
    [[.attack ["Bear Cub"], .wait .main2, .cast "Luminous Rebuke", .pick ["Bear Cub"]]] fun r => [("destroyed", yard r "Bear Cub" == 1)],
  t "Raise the Past" [{ field := rainbow, hand := [c "Raise the Past"], graveyard := [c "Bear Cub", c "Serra Angel", c "Opt"] }, { graveyard := [c "Savannah Lions"] }]
    [[.cast "Raise the Past"]] fun r => [("bear", onField r "Bear Cub" == 1), ("not the angel", yard r "Serra Angel" == 1), ("not theirs", yard r "Savannah Lions" == 1)],
  t "Skyknight Squire" [{ field := c "Skyknight Squire" :: rainbow, hand := [c "Release the Dogs"] }, {}]
    [[.cast "Release the Dogs"]]
    fun r => [("5/5", r.pt "Skyknight Squire" == some (5, 5)), ("flying", r.has "Skyknight Squire" .flying),
      ("knight", (r.named .battlefield "Skyknight Squire").any fun o => (r.game.env.chars o).hasSubtype (.creature .knight))],
  t "Valkyrie's Call" [{ field := [c "Valkyrie's Call", c "Bear Cub"] ++ rainbow, hand := [c "Stab"] }, {}]
    [[.cast "Stab", .pick ["Bear Cub"]]]
    fun r => [("3/3 flyer", r.pt "Bear Cub" == some (3, 3) && r.has "Bear Cub" .flying)],
  t "Angel of Finality" [{ field := rainbow, hand := [c "Angel of Finality"], graveyard := [c "Opt"] }, { graveyard := [c "Bear Cub", c "Opt"] }]
    [[.cast "Angel of Finality", .pick ["player 1"]]] fun r => [("exiled", exiled r "Bear Cub" == 1), ("mine stays", yard r "Opt" == 1)],
  t "Banishing Light, then Disenchant" [{ field := rainbow, hand := [c "Banishing Light", c "Disenchant"] }, { field := [c "Bear Cub"] }]
    [[.cast "Banishing Light", .pick ["Bear Cub"], .resolve, .cast "Disenchant", .pick ["Banishing Light"]]]
    fun r => [("came back", r.count .battlefield "Bear Cub" (some 1) == 1), ("light gone", yard r "Banishing Light" == 1)],
  t "Banishing Light exiles" [{ field := rainbow, hand := [c "Banishing Light"] }, { field := [c "Bear Cub"] }]
    [[.cast "Banishing Light", .pick ["Bear Cub"]]] fun r => [("exiled", exiled r "Bear Cub" == 1)],
  t "Stroke of Midnight" [{ field := rainbow, hand := [c "Stroke of Midnight"] }, { field := [c "Bear Cub"] }]
    [[.cast "Stroke of Midnight", .pick ["Bear Cub"]]] fun r => [("their human", r.count .battlefield "Human" (some 1) == 1), ("dead", yard r "Bear Cub" == 1)],
  t "Angelic Destiny returns to hand" [{ field := c "Bear Cub" :: rainbow, hand := [c "Angelic Destiny", c "Bake into a Pie"] }, {}]
    [[.cast "Angelic Destiny", .pick ["Bear Cub"], .resolve, .cast "Bake into a Pie", .pick ["Bear Cub"]]]
    fun r => [("back in hand", inHand r "Angelic Destiny" == 1), ("bear dead", yard r "Bear Cub" == 1)],
  t "Charming Prince returns it at the end step" [{ field := c "Cloudblazer" :: rainbow, hand := [c "Charming Prince"] }, {}]
    [[.cast "Charming Prince", .pick ["mode 2"], .pick ["Cloudblazer"], .resolve, .wait .upkeep]]
    fun r => [("back", onField r "Cloudblazer" == 1), ("its trigger", r.life 0 == 22)],
  t "Fumigate" [{ field := c "Bear Cub" :: rainbow, hand := [c "Fumigate"] }, { field := [c "Swab Goblin", c "Predator Ooze"] }]
    [[.cast "Fumigate"]] fun r => [("two destroyed", r.life 0 == 22)],
  t "Felidar Retreat" [{ field := [c "Felidar Retreat", c "Bear Cub"], hand := [c "Forest"] }, {}]
    [[.play "Forest", .pick ["mode 1"]]] fun r => [("3/3", r.pt "Bear Cub" == some (3, 3)), ("vigilance", r.has "Bear Cub" .vigilance)],
  t "Regal Caracal" [{ field := rainbow, hand := [c "Regal Caracal"] }, {}] [[.cast "Regal Caracal"]]
    fun r => [("two 2/2 lifelinkers", onField r "Cat" == 2 && r.pt "Cat" == some (2, 2) && r.has "Cat" .lifelink)],
  t "Angel of Vitality" [{ field := c "Angel of Vitality" :: rainbow, hand := [c "Moment of Triumph"], life := 22 }, {}]
    [[.cast "Moment of Triumph", .pick ["Angel of Vitality"]]] fun r => [("plus one", r.life 0 == 25), ("6/6", r.pt "Angel of Vitality" == some (6, 6))],
  t "Jazal Goldmane" [{ field := [c "Jazal Goldmane", c "Bear Cub"] ++ rainbow }, {}]
    [[.attack ["Jazal Goldmane", "Bear Cub"], .wait .declareAttackers, .use "Jazal Goldmane", .wait .endCombat]]
    fun r => [("6 + 4", r.life 1 == 10)] ]

def blueTests : List Test := [
  t "Archmage of Runes" [{ field := [c "Archmage of Runes", c "Island", c "Island"], hand := [c "Quick Study"] }, {}]
    [[.cast "Quick Study"]] fun r => [("three cards", r.handSize 0 == 3)],
  t "Curator of Destinies" [{ field := rainbow, hand := [c "Curator of Destinies"], library := [c "Opt", c "Cancel", c "Negate", c "Bear Cub", c "Stab"] }, {}]
    [[.cast "Curator of Destinies", .pick ["Opt", "Cancel"]], [.pick ["face-up pile"]]]
    fun r => [("hand", r.handSize 0 == 3 && inHand r "Stab" == 1), ("graveyard", yard r "Opt" == 1 && yard r "Cancel" == 1)],
  t "Drake Hatcher" [{ field := [c "Drake Hatcher"] }, {}] [[.attack ["Drake Hatcher"], .wait .endCombat]]
    fun r => [("counter", r.counters "Drake Hatcher" (.named "incubation") == 1)],
  tt "Drake Hatcher hatches" [{ field := [c "Drake Hatcher"] }, {}] (withCounters "Drake Hatcher" (.named "incubation") 4)
    [[.use "Drake Hatcher"]] fun r => [("drake", r.pt "Drake" == some (2, 2)), ("one left", r.counters "Drake Hatcher" (.named "incubation") == 1)],
  t "second card each turn" [{ field := [c "Erudite Wizard", c "Homunculus Horde", c "Mischievous Mystic"] ++ rainbow, hand := [c "Quick Study"] }, {}]
    [[.cast "Quick Study"]]
    fun r => [("wizard", r.pt "Erudite Wizard" == some (3, 4)), ("copied", onField r "Homunculus Horde" == 2), ("faerie", onField r "Faerie" == 1)],
  t "Faebloom Trick" [{ field := rainbow, hand := [c "Faebloom Trick"] }, { field := [c "Bear Cub"] }]
    [[.cast "Faebloom Trick", .pick ["Bear Cub"]]] fun r => [("faeries", onField r "Faerie" == 2), ("tapped", r.tapped "Bear Cub")],
  t "High Fae Trickster: sorceries at instant speed" [{ field := c "High Fae Trickster" :: rainbow, hand := [c "Dragon Fodder"] }, {}]
    [[.wait .upkeep, .cast "Dragon Fodder"]] fun r => [("in upkeep", r.game.step == .upkeep), ("goblins", onField r "Goblin" == 2)],
  t "Inspiration from Beyond" [{ field := rainbow, hand := [c "Inspiration from Beyond"], library := [c "Opt", c "Bear Cub", c "Bear Cub"] }, {}]
    [[.cast "Inspiration from Beyond"]] fun r => [("Opt", inHand r "Opt" == 1), ("milled", yard r "Bear Cub" == 2)],
  t "Kaito" [{ field := c "Bear Cub" :: rainbow, hand := [c "Kaito, Cunning Infiltrator"] }, { field := [c "Swab Goblin"] }]
    [[.cast "Kaito, Cunning Infiltrator", .resolve, .use "Kaito, Cunning Infiltrator" 0, .pick ["Bear Cub"], .resolve, .attack ["Bear Cub"], .wait .endCombat],
     [.wait .endCombat]]
    fun r => [("unblocked", r.life 1 == 18), ("3 + 1 + 1", r.counters "Kaito, Cunning Infiltrator" .loyalty == 5)],
  tt "Kaito's emblem" [{ field := c "Kaito, Cunning Infiltrator" :: rainbow, hand := [c "Opt"] }, {}] (withCounters "Kaito, Cunning Infiltrator" .loyalty 9)
    [[.use "Kaito, Cunning Infiltrator" 2, .resolve, .cast "Opt"]] fun r => [("ninja", onField r "Ninja" == 1), ("Kaito is gone", yard r "Kaito, Cunning Infiltrator" == 1)],
  t "Kiora makes Scion of the Deep" [{ field := [c "Kiora, the Rising Tide"], graveyard := lands 7 (c "Opt") }, {}]
    [[.attack ["Kiora, the Rising Tide"], .yes, .wait .endCombat]] fun r => [("8/8", r.pt "Scion of the Deep" == some (8, 8))],
  t "Lunar Insight" [{ field := [c "Bear Cub", c "Savannah Lions", c "Serra Angel", c "Swab Goblin"] ++ rainbow, hand := [c "Lunar Insight"] }, {}]
    [[.cast "Lunar Insight"]] fun r => [("three", r.handSize 0 == 3)],
  t "raid" [{ field := c "Bear Cub" :: rainbow, hand := [c "Skyship Buccaneer"] }, {}]
    [[.attack ["Bear Cub"], .wait .main2, .cast "Skyship Buccaneer"]] fun r => [("drew", r.handSize 0 == 1)],
  t "raid without attacking" [{ field := c "Bear Cub" :: rainbow, hand := [c "Skyship Buccaneer"] }, {}]
    [[.cast "Skyship Buccaneer"]] fun r => [("didn't draw", r.handSize 0 == 0)],
  t "Sphinx of Forgotten Lore grants flashback" [{ field := c "Sphinx of Forgotten Lore" :: rainbow, graveyard := [c "Quick Study"] }, {}]
    [[.attack ["Sphinx of Forgotten Lore"], .pick ["Quick Study"], .wait .declareAttackers, .resolve, .cast "Quick Study", .wait .endCombat]]
    fun r => [("drew two", r.handSize 0 == 2), ("exiled", exiled r "Quick Study" == 1)],
  t "Uncharted Voyage: the owner chooses" [{ field := rainbow, hand := [c "Uncharted Voyage"] }, { field := [c "Bear Cub"] }]
    [[.cast "Uncharted Voyage", .pick ["Bear Cub"]]] fun r => [("in library", r.count .library "Bear Cub" == 1)],
  t "Imprisoned in the Moon" [{ field := rainbow, hand := [c "Imprisoned in the Moon"] }, { field := [c "Serra Angel"] }]
    [[.cast "Imprisoned in the Moon", .pick ["Serra Angel"]]]
    fun r => [("a land", (r.named .battlefield "Serra Angel").any fun o => (r.game.env.chars o).isLand && !(r.game.env.chars o).isCreature),
      ("colorless", (r.named .battlefield "Serra Angel").any fun o => (r.game.env.chars o).colors.isEmpty), ("no flying", !r.has "Serra Angel" .flying)],
  t "An Offer You Can't Refuse" [{ field := rainbow, hand := [c "Boltwave"] }, { field := [c "Island"], hand := [c "An Offer You Can't Refuse"] }]
    [[.cast "Boltwave"], [.cast "An Offer You Can't Refuse"]] fun r => [("countered", r.life 1 == 20), ("treasures", r.count .battlefield "Treasure" (some 0) == 2)],
  t "Omniscience" [{ field := [c "Omniscience"], hand := [c "Koma, World-Eater"] }, {}]
    [[.cast "Koma, World-Eater" 1]] fun r => [("free", onField r "Koma, World-Eater" == 1)],
  t "Run Away Together needs different controllers" [{ field := [c "Bear Cub", c "Savannah Lions"] ++ rainbow, hand := [c "Run Away Together"] }, { field := [c "Swab Goblin"] }]
    [[.cast "Run Away Together", .pick ["Bear Cub"], .pick ["Swab Goblin"]]] fun r => [("both", inHand r "Bear Cub" == 1 && inHand r "Swab Goblin" 1 == 1)],
  t "Time Stop" [{ field := rainbow, hand := [c "Dragon Fodder"] }, { field := rainbow, hand := [c "Time Stop"] }]
    [[.cast "Dragon Fodder"], [.cast "Time Stop", .wait .upkeep]] fun r => [("no goblins", onField r "Goblin" == 0), ("exiled", exiled r "Dragon Fodder" == 1), ("next turn", r.game.turn == 6)],
  t "Extravagant Replication" [{ field := [c "Extravagant Replication", c "Bear Cub"] }, {}]
    [[.wait .upkeep true, .pick ["Bear Cub"], .wait .main1]] fun r => [("two bears", onField r "Bear Cub" == 2)],
  t "Harbinger of the Tides with flash" [{ field := lands 4 island, hand := [c "Harbinger of the Tides"] }, { field := [c "Bear Cub"] }]
    [[.wait .upkeep, .wait .declareAttackers, .cast "Harbinger of the Tides" 1, .pick ["Bear Cub"], .yes, .wait .endCombat], [.wait .main1 true, .attack ["Bear Cub"]]]
    fun r => [("bounced", inHand r "Bear Cub" 1 == 1), ("during combat", r.life 0 == 20)],
  t "River's Rebuke" [{ field := rainbow, hand := [c "River's Rebuke"] }, { field := [c "Bear Cub", c "Forest", c "Goldvein Pick"] }]
    [[.cast "River's Rebuke", .pick ["player 1"]]] fun r => [("two returned", r.handSize 1 == 2), ("land stays", r.count .battlefield "Forest" (some 1) == 1)],
  t "Voracious Greatshark" [{ field := rainbow, hand := [c "Bear Cub"] }, { field := rainbow, hand := [c "Voracious Greatshark"] }]
    [[.cast "Bear Cub"], [.cast "Voracious Greatshark", .pick ["Bear Cub"]]] fun r => [("countered", yard r "Bear Cub" == 1)],
  t "Finale of Revelation for 10" [{ field := lands 12 island ++ lands 1 (c "Bear Cub"), hand := [c "Finale of Revelation"], graveyard := [c "Opt"] }, {}]
    [[.cast "Finale of Revelation", .num 10]] fun r => [("ten cards", r.handSize 0 == 10), ("exiled", exiled r "Finale of Revelation" == 1), ("graveyard shuffled in", (r.game.player 0).graveyard.isEmpty)],
  t "Confiscate" [{ field := rainbow, hand := [c "Confiscate"] }, { field := [c "Serra Angel"] }]
    [[.cast "Confiscate", .pick ["Serra Angel"]]] fun r => [("mine", r.count .battlefield "Serra Angel" (some 0) == 1)],
  t "Rite of Replication, kicked" [{ field := rainbow, hand := [c "Rite of Replication"] }, { field := [c "Bear Cub"] }]
    [[.cast "Rite of Replication", .yes, .pick ["Bear Cub"]]] fun r => [("five", r.count .battlefield "Bear Cub" (some 0) == 5)],
  t "Aetherize" [{ field := [c "Bear Cub", c "Swab Goblin"] }, { field := rainbow, hand := [c "Aetherize"] }]
    [[.attack ["Bear Cub", "Swab Goblin"], .wait .endCombat], [.wait .declareAttackers, .cast "Aetherize"]] fun r => [("returned", r.handSize 0 == 2), ("no damage", r.life 1 == 20)] ]

def blackTests : List Test := [
  t "Abyssal Harvester" [{ field := c "Abyssal Harvester" :: rainbow, hand := [c "Bake into a Pie"] }, { field := [c "Serra Angel"] }]
    [[.cast "Bake into a Pie", .pick ["Serra Angel"], .resolve, .use "Abyssal Harvester", .pick ["Serra Angel"]]]
    fun r => [("copy", r.count .battlefield "Serra Angel" (some 0) == 1), ("nightmare", (r.named .battlefield "Serra Angel").any fun o => (r.game.env.chars o).hasSubtype (.creature .nightmare))],
  t "Blasphemous Edict for {B}" [{ field := swamp :: lands 13 (c "Savannah Lions"), hand := [c "Blasphemous Edict"] }, { field := [c "Bear Cub"] }]
    [[.cast "Blasphemous Edict" 1]] fun r => [("all gone", onField r "Savannah Lions" == 0 && onField r "Bear Cub" == 0)],
  tt "Blasphemous Edict for {B} from exile" [{ field := swamp :: c "Chandra, Flameshaper" :: lands 13 (c "Savannah Lions"),
                                                   library := [c "Blasphemous Edict", c "Opt", c "Opt"] }, {}] (withCounters "Chandra, Flameshaper" .loyalty 6)
    [[.use "Chandra, Flameshaper", .pick ["Blasphemous Edict"], .resolve, .cast "Blasphemous Edict" 1]]
    fun r => [("all gone", onField r "Savannah Lions" == 0), ("mana left", !(r.game.player 0).mana.isEmpty)],
  t "Bloodthirsty Conqueror" [{ field := c "Bloodthirsty Conqueror" :: rainbow, hand := [c "Boltwave"] }, {}] [[.cast "Boltwave"]]
    fun r => [("gained", r.life 0 == 23), ("lost", r.life 1 == 17)],
  t "High-Society Hunter" [{ field := [c "High-Society Hunter", c "Bear Cub"] }, {}] [[.attack ["High-Society Hunter"], .yes, .wait .endCombat]]
    fun r => [("6/4", r.pt "High-Society Hunter" == some (6, 4)), ("drew", r.handSize 0 == 1), ("sacrificed", yard r "Bear Cub" == 1)],
  t "Infernal Vessel returns once" [{ field := c "Infernal Vessel" :: rainbow, hand := [c "Bake into a Pie"] }, { field := rainbow, hand := [c "Bake into a Pie"] }]
    [[.cast "Bake into a Pie", .pick ["Infernal Vessel"], .wait .main1], [.wait .main1, .resolve]]
    fun r => [("4/3", r.pt "Infernal Vessel" == some (4, 3)), ("a Demon", (r.named .battlefield "Infernal Vessel").any fun o => (r.game.env.chars o).hasSubtype (.creature .demon))],
  t "Midnight Snack" [{ field := [c "Midnight Snack", c "Bear Cub"] ++ rainbow, hand := [c "Moment of Triumph"] }, {}]
    [[.cast "Moment of Triumph", .pick ["Bear Cub"], .resolve, .use "Midnight Snack"]] fun r => [("lost 2", r.life 1 == 18)],
  t "Nine-Lives Familiar" [{ field := rainbow 5, hand := [c "Nine-Lives Familiar", c "Bake into a Pie"] }, {}]
    [[.cast "Nine-Lives Familiar", .resolve, .cast "Bake into a Pie", .pick ["Nine-Lives Familiar"], .resolve, .wait .upkeep]]
    fun r => [("seven left", r.counters "Nine-Lives Familiar" (.named "revival") == 7)],
  t "Revenge of the Rats" [{ field := rainbow, hand := [c "Revenge of the Rats"], graveyard := [c "Bear Cub", c "Swab Goblin", c "Opt"] }, {}]
    [[.cast "Revenge of the Rats"]] fun r => [("two rats", onField r "Rat" == 2), ("tapped", r.tapped "Rat")],
  t "Soul-Shackled Zombie: a single graveyard" [{ field := rainbow, hand := [c "Soul-Shackled Zombie"], graveyard := [c "Opt"] }, { graveyard := [c "Bear Cub", c "Negate"] }]
    [[.cast "Soul-Shackled Zombie", .pick ["Bear Cub"], .pick ["Negate"]]] fun r => [("two exiled", exiled r "Bear Cub" + exiled r "Negate" == 2), ("drained", r.life 1 == 18 && r.life 0 == 22)],
  t "Tinybones steals" [{ field := [c "Tinybones, Bauble Burglar", c "Swamp", c "Swamp"], hand := [c "Duress"] }, { hand := [c "Opt"] }]
    [[.cast "Duress", .pick ["player 1"], .resolve, .cast "Opt"]] fun r => [("drew", r.handSize 0 == 1), ("in its owner's graveyard", (r.game.player 1).graveyard.length == 1)],
  t "Tragic Banshee, morbid" [{ field := c "Bear Cub" :: rainbow, hand := [c "Stab", c "Tragic Banshee"] }, { field := [c "Quakestrider Ceratops"] }]
    [[.cast "Stab", .pick ["Bear Cub"], .resolve, .cast "Tragic Banshee"]] fun r => [("-13/-13", yard r "Quakestrider Ceratops" == 1)],
  t "Tragic Banshee kills" [{ field := c "Bear Cub" :: rainbow, hand := [c "Stab", c "Tragic Banshee"] }, { field := [c "Aggressive Mammoth"] }]
    [[.cast "Stab", .pick ["Bear Cub"], .resolve, .cast "Tragic Banshee"]] fun r => [("dead", yard r "Aggressive Mammoth" == 1)],
  t "Zul Ashur" [{ field := c "Zul Ashur, Lich Lord" :: rainbow, graveyard := [c "Diregraf Ghoul"] }, {}]
    [[.use "Zul Ashur, Lich Lord", .resolve, .cast "Diregraf Ghoul"]] fun r => [("cast", onField r "Diregraf Ghoul" == 1), ("enters tapped", r.tapped "Diregraf Ghoul")],
  t "Fake Your Own Death" [{ field := c "Bear Cub" :: rainbow, hand := [c "Fake Your Own Death", c "Bake into a Pie"] }, {}]
    [[.cast "Fake Your Own Death", .pick ["Bear Cub"], .resolve, .cast "Bake into a Pie", .pick ["Bear Cub"]]]
    fun r => [("back, tapped", onField r "Bear Cub" == 1 && r.tapped "Bear Cub"), ("treasure", onField r "Treasure" == 1)],
  t "Liliana" [{ field := [c "Bear Cub", c "Swab Goblin"] ++ rainbow, hand := [c "Liliana, Dreadhorde General"] }, { field := [c "Serra Angel"] }]
    [[.cast "Liliana, Dreadhorde General", .resolve, .use "Liliana, Dreadhorde General" 1]]
    fun r => [("two cards", r.handSize 0 == 2), ("angel gone", yard r "Serra Angel" == 1), ("loyalty", r.counters "Liliana, Dreadhorde General" .loyalty == 2)],
  t "Painful Quandary" [{ field := c "Painful Quandary" :: rainbow }, { field := rainbow, hand := [c "Opt"] }]
    [[.wait .upkeep], [.cast "Opt", .no]] fun r => [("lost 5", r.life 1 == 15)],
  t "Pilfer" [{ field := rainbow, hand := [c "Pilfer"] }, { hand := [c "Forest", c "Serra Angel", c "Opt"] }]
    [[.cast "Pilfer", .pick ["player 1"], .pick ["Serra Angel"]]] fun r => [("discarded", yard r "Serra Angel" == 1), ("two left", r.handSize 1 == 2)],
  t "Reassembling Skeleton" [{ field := rainbow, graveyard := [c "Reassembling Skeleton"] }, {}]
    [[.use "Reassembling Skeleton"]] fun r => [("back, tapped", r.tapped "Reassembling Skeleton")],
  t "Rise of the Dark Realms" [{ field := rainbow, hand := [c "Rise of the Dark Realms"], graveyard := [c "Bear Cub"] }, { graveyard := [c "Serra Angel"] }]
    [[.cast "Rise of the Dark Realms"]] fun r => [("both mine", r.count .battlefield "Bear Cub" (some 0) == 1 && r.count .battlefield "Serra Angel" (some 0) == 1)],
  t "Demonic Pact: a different mode each time" [{ field := [c "Demonic Pact"] }, { hand := [c "Opt"] }]
    [[.wait .upkeep true, .pick ["mode 0"], .pick ["player 1"], .wait .main1, .wait .upkeep true, .pick ["mode 1"], .wait .main1]]
    fun r => [("drained once", r.life 1 == 16 && r.life 0 == 24), ("then discarded", yard r "Opt" == 1)],
  t "Demonic Pact: the last mode" [{ field := [c "Demonic Pact"] }, {}]
    [[.wait .upkeep true, .pick ["mode 0"], .wait .main1, .wait .upkeep true, .pick ["mode 1"], .wait .main1,
      .wait .upkeep true, .pick ["mode 2"], .wait .main1, .wait .upkeep true]] fun r => [("lost", r.won 1)],
  t "Desecration Demon" [{ field := [c "Desecration Demon"] }, { field := [c "Bear Cub"] }]
    [[.wait .main2], [.yes]] fun r => [("tapped", r.tapped "Desecration Demon"), ("7/7", r.pt "Desecration Demon" == some (7, 7)), ("sacrificed", yard r "Bear Cub" == 1)],
  t "Dread Summons" [{ field := rainbow, hand := [c "Dread Summons"], library := [c "Bear Cub", c "Opt"] }, { library := [c "Serra Angel", c "Bear Cub"] }]
    [[.cast "Dread Summons", .num 2]] fun r => [("three zombies", onField r "Zombie" == 3), ("tapped", r.tapped "Zombie")],
  t "Myojin of Night's Reach" [{ field := rainbow, hand := [c "Myojin of Night's Reach"] }, { hand := [c "Opt", c "Opt"] }]
    [[.cast "Myojin of Night's Reach", .resolve, .use "Myojin of Night's Reach"]] fun r => [("discarded", r.handSize 1 == 0), ("no longer indestructible", !r.has "Myojin of Night's Reach" .indestructible)],
  t "Tribute to Hunger" [{ field := rainbow, hand := [c "Tribute to Hunger"] }, { field := [c "Aegis Turtle"] }]
    [[.cast "Tribute to Hunger", .pick ["player 1"]]] fun r => [("gained 5", r.life 0 == 25)],
  t "Wishclaw Talisman" [{ field := rainbow, hand := [c "Wishclaw Talisman"], library := [c "Opt", c "Serra Angel"] }, {}]
    [[.cast "Wishclaw Talisman", .resolve, .use "Wishclaw Talisman", .pick ["Serra Angel"]]]
    fun r => [("found", inHand r "Serra Angel" == 1), ("given away", r.count .battlefield "Wishclaw Talisman" (some 1) == 1), ("two counters", r.counters "Wishclaw Talisman" (.named "wish") == 2)],
  t "Feed the Swarm" [{ field := rainbow, hand := [c "Feed the Swarm"] }, { field := [c "Serra Angel"] }]
    [[.cast "Feed the Swarm", .pick ["Serra Angel"]]] fun r => [("lost 5", r.life 0 == 15)],
  t "Massacre Wurm" [{ field := rainbow, hand := [c "Massacre Wurm"] }, { field := [c "Bear Cub", c "Swab Goblin", c "Serra Angel"] }]
    [[.cast "Massacre Wurm"]] fun r => [("lost 4", r.life 1 == 16), ("angel 2/2", r.pt "Serra Angel" == some (2, 2))],
  t "Vampire Gourmand" [{ field := [c "Vampire Gourmand", c "Bear Cub"] }, { field := [c "Swab Goblin"] }]
    [[.attack ["Vampire Gourmand"], .yes, .wait .endCombat]] fun r => [("unblocked", r.life 1 == 18), ("drew", r.handSize 0 == 1)],
  t "Eaten Alive with mana" [{ field := lands 5 swamp, hand := [c "Eaten Alive"] }, { field := [c "Serra Angel"] }]
    [[.cast "Eaten Alive", .pick ["mode 1"], .pick ["Serra Angel"]]] fun r => [("exiled", exiled r "Serra Angel" == 1)] ]

def redTests : List Test := [
  t "Bulk Up" [{ field := c "Bear Cub" :: rainbow, hand := [c "Giant Growth", c "Bulk Up"] }, {}]
    [[.cast "Giant Growth", .pick ["Bear Cub"], .resolve, .cast "Bulk Up", .pick ["Bear Cub"]]] fun r => [("10/5", r.pt "Bear Cub" == some (10, 5))],
  t "Chandra: mana and a card" [{ field := lands 7 mountain, hand := [c "Chandra, Flameshaper"], library := [c "Boltwave", c "Opt", c "Opt"] }, {}]
    [[.cast "Chandra, Flameshaper", .resolve, .use "Chandra, Flameshaper", .pick ["Boltwave"], .resolve, .cast "Boltwave"]]
    fun r => [("three exiled, one cast", exiled r "Opt" == 2), ("damage", r.life 1 == 17)],
  tt "Chandra: divided damage" [{ field := [c "Chandra, Flameshaper"] }, { field := [c "Serra Angel", c "Aegis Turtle"] }] (withCounters "Chandra, Flameshaper" .loyalty 6)
    [[.use "Chandra, Flameshaper" 1, .pick ["Serra Angel", "Aegis Turtle"], .num 4]] fun r => [("angel", yard r "Serra Angel" == 1), ("turtle took 4", onField r "Aegis Turtle" == 1)],
  t "Electroduplicate" [{ field := c "Bear Cub" :: rainbow, hand := [c "Electroduplicate"] }, {}]
    [[.cast "Electroduplicate", .pick ["Bear Cub"], .resolve, .attack ["Bear Cub", "Bear Cub"], .wait .endCombat]] fun r => [("both attack", r.life 1 == 16)],
  t "Electroduplicate's token is sacrificed" [{ field := c "Bear Cub" :: rainbow, hand := [c "Electroduplicate"] }, {}]
    [[.cast "Electroduplicate", .pick ["Bear Cub"], .resolve, .wait .upkeep]] fun r => [("one bear", onField r "Bear Cub" == 1)],
  t "Fiery Annihilation" [{ field := rainbow, hand := [c "Fiery Annihilation"] }, { field := [c "Serra Angel"] ++ rainbow, hand := [c "Celestial Armor"] }]
    [[.wait .main1 false, .wait .upkeep true, .cast "Fiery Annihilation", .pick ["Serra Angel"], .pick ["Celestial Armor"]], [.wait .main1 true, .cast "Celestial Armor"]]
    fun r => [("both exiled", exiled r "Serra Angel" == 1 && exiled r "Celestial Armor" == 1)],
  t "Goblin Negotiation: excess damage" [{ field := rainbow, hand := [c "Goblin Negotiation"] }, { field := [c "Bear Cub"] }]
    [[.cast "Goblin Negotiation", .num 5, .pick ["Bear Cub"]]] fun r => [("three goblins", onField r "Goblin" == 3)],
  t "Kellan levels up" [{ field := c "Kellan, Planar Trailblazer" :: rainbow }, {}]
    [[.use "Kellan, Planar Trailblazer" 0, .resolve, .use "Kellan, Planar Trailblazer" 1, .resolve, .attack ["Kellan, Planar Trailblazer"], .wait .endCombat]]
    fun r => [("6 damage", r.life 1 == 14), ("impulse twice", r.game.exile.length == 2)],
  t "Kellan can't skip a level" [{ field := c "Kellan, Planar Trailblazer" :: rainbow }, {}]
    [[.use "Kellan, Planar Trailblazer" 1]] fun r => [("still 2/1", r.pt "Kellan, Planar Trailblazer" == some (2, 1))],
  t "Slumbering Cerberus" [{ field := [c "Slumbering Cerberus"] }, {}]
    [[.attack ["Slumbering Cerberus"], .wait .upkeep true, .wait .main1]] fun r => [("stays tapped", r.tapped "Slumbering Cerberus")],
  t "Twinflame Tyrant" [{ field := c "Twinflame Tyrant" :: rainbow, hand := [c "Boltwave"] }, {}] [[.cast "Boltwave"]] fun r => [("6", r.life 1 == 14)],
  t "Drakuseth" [{ field := [c "Drakuseth, Maw of Flames"] }, { field := [c "Bear Cub", c "Swab Goblin"] }]
    [[.attack ["Drakuseth, Maw of Flames"], .pick ["player 1"], .pick ["Bear Cub", "Swab Goblin"], .wait .endCombat]]
    fun r => [("4 + 7", r.life 1 == 9), ("both died", yard r "Bear Cub" == 1 && yard r "Swab Goblin" == 1)],
  t "Etali" [{ field := [c "Etali, Primal Storm"], library := [c "Boltwave"] }, { library := [c "Serra Angel"] }]
    [[.attack ["Etali, Primal Storm"], .pick ["Boltwave"], .pick ["Serra Angel"], .wait .endCombat]]
    fun r => [("3 + 6", r.life 1 == 11), ("their angel, mine", r.count .battlefield "Serra Angel" (some 0) == 1)],
  t "Flamewake Phoenix" [{ field := [c "Fire Elemental", c "Mountain"], graveyard := [c "Flamewake Phoenix"] }, {}]
    [[.yes, .wait .endCombat]] fun r => [("back and attacking", r.life 1 == 18)],
  t "Hidetsugu's Second Rite" [{ field := rainbow, hand := [c "Hidetsugu's Second Rite"] }, { life := 10 }]
    [[.cast "Hidetsugu's Second Rite", .pick ["player 1"]]] fun r => [("won", r.won 0)],
  t "Involuntary Employment" [{ field := rainbow, hand := [c "Involuntary Employment"] }, { field := [c "Serra Angel"] }]
    [[.cast "Involuntary Employment", .pick ["Serra Angel"], .resolve, .attack ["Serra Angel"], .wait .endCombat]] fun r => [("hit", r.life 1 == 16), ("treasure", onField r "Treasure" == 1)],
  t "stolen creatures go back" [{ field := rainbow, hand := [c "Involuntary Employment"] }, { field := [c "Serra Angel"] }]
    [[.cast "Involuntary Employment", .pick ["Serra Angel"], .resolve, .wait .upkeep]] fun r => [("theirs again", r.count .battlefield "Serra Angel" (some 1) == 1)],
  t "Krenko" [{ field := [c "Krenko, Mob Boss", c "Swab Goblin"] }, {}] [[.use "Krenko, Mob Boss"]] fun r => [("two", onField r "Goblin" == 2)],
  t "Heartfire Immolator: last known power" [{ field := c "Heartfire Immolator" :: rainbow, hand := [c "Opt"] }, { field := [c "Aegis Turtle", c "Mindsparker"] }]
    [[.cast "Opt", .resolve, .use "Heartfire Immolator", .pick ["Aegis Turtle"]]] fun r => [("3 damage", (r.named .battlefield "Aegis Turtle").any fun o => (r.game.obj o).damage == 3)],
  t "Thrill of Possibility" [{ field := rainbow, hand := [c "Thrill of Possibility", c "Bear Cub"] }, {}] [[.cast "Thrill of Possibility"]]
    fun r => [("discarded", yard r "Bear Cub" == 1), ("drew two", r.handSize 0 == 2)],
  t "Ball Lightning" [{ field := rainbow, hand := [c "Ball Lightning"] }, {}]
    [[.cast "Ball Lightning", .resolve, .attack ["Ball Lightning"], .wait .upkeep]] fun r => [("6", r.life 1 == 14), ("gone", yard r "Ball Lightning" == 1)],
  t "Bolt Bend" [{ field := rainbow, hand := [c "Burst Lightning"] }, { field := [c "Mountain", c "Fire Elemental"], hand := [c "Bolt Bend"] }]
    [[.cast "Burst Lightning", .no, .pick ["player 1"]], [.cast "Bolt Bend", .pick ["player 0"]]] fun r => [("redirected", r.life 0 == 18 && r.life 1 == 20)],
  t "Dragon Mage" [{ field := [c "Dragon Mage"], hand := [c "Opt"] }, { hand := [c "Opt", c "Opt"] }]
    [[.attack ["Dragon Mage"], .wait .endCombat]] fun r => [("seven each", r.handSize 0 == 7 && r.handSize 1 == 7), ("discarded", yard r "Opt" == 3)],
  t "Harmless Offering" [{ field := c "Bear Cub" :: rainbow, hand := [c "Harmless Offering"] }, {}]
    [[.cast "Harmless Offering", .pick ["player 1"], .pick ["Bear Cub"]]] fun r => [("theirs", r.count .battlefield "Bear Cub" (some 1) == 1)],
  t "Hoarding Dragon" [{ field := rainbow, hand := [c "Hoarding Dragon", c "Bake into a Pie"], library := [c "Goldvein Pick"] }, {}]
    [[.cast "Hoarding Dragon", .yes, .pick ["Goldvein Pick"], .resolve, .cast "Bake into a Pie", .pick ["Hoarding Dragon"], .yes]]
    fun r => [("in hand", inHand r "Goldvein Pick" == 1)],
  t "Dropkick Bomber" [{ field := [c "Dropkick Bomber", c "Swab Goblin", c "Mountain"] }, {}]
    [[.use "Dropkick Bomber", .resolve, .attack ["Swab Goblin"], .wait .endCombat]] fun r => [("3 damage", r.life 1 == 17), ("sacrificed", yard r "Swab Goblin" == 1)],
  t "Giant Cindermaw" [{ field := c "Giant Cindermaw" :: rainbow, hand := [c "Moment of Triumph"] }, {}]
    [[.cast "Moment of Triumph", .pick ["Giant Cindermaw"]]] fun r => [("resolved", r.pt "Giant Cindermaw" == some (6, 5)), ("no life", r.life 0 == 20)] ]

def greenTests : List Test := [
  t "Quilled Greatwurm tramples: one trigger for all the damage"
    [{ field := [c "Quilled Greatwurm", bear "Watcher" 1 1 [whenever (.countersPut .each none .mine) (.gainLife .you 1)]] },
     { field := [c "Bear Cub"] }]
    [[.attack ["Quilled Greatwurm"], .num 5, .wait .endCombat], [.block [("Bear Cub", "Quilled Greatwurm")]]]
    fun r => [("seven counters", r.counters "Quilled Greatwurm" .p1p1 == 7), ("at once", r.life 0 == 21), ("trampled", r.life 1 == 15)],
  tt "Quilled Greatwurm from the graveyard" [{ field := c "Bear Cub" :: rainbow, graveyard := [c "Quilled Greatwurm"] }, {}] (withCounters "Bear Cub" .p1p1 7)
    [[.cast "Quilled Greatwurm"]] fun r => [("cast", onField r "Quilled Greatwurm" == 1), ("six removed", r.counters "Bear Cub" .p1p1 == 1)],
  t "Quilled Greatwurm grows creatures" [{ field := [c "Quilled Greatwurm"] }, {}] [[.attack ["Quilled Greatwurm"], .wait .endCombat]]
    fun r => [("14/14", r.pt "Quilled Greatwurm" == some (14, 14))],
  t "Mossborn Hydra" [{ field := rainbow, hand := [c "Mossborn Hydra", c "Forest"] }, {}] [[.cast "Mossborn Hydra", .resolve, .play "Forest"]] fun r => [("2/2", r.pt "Mossborn Hydra" == some (2, 2))],
  t "Felling Blow" [{ field := c "Bear Cub" :: rainbow, hand := [c "Felling Blow"] }, { field := [c "Mindsparker", c "Serra Angel"] }]
    [[.cast "Felling Blow", .pick ["Bear Cub"], .pick ["Serra Angel"]]] fun r => [("3 damage", (r.named .battlefield "Serra Angel").any fun o => (r.game.obj o).damage == 3)],
  t "Spinner of Souls" [{ field := [c "Spinner of Souls", c "Swab Goblin"] ++ rainbow, hand := [c "Stab"], library := [c "Opt", c "Opt", c "Bear Cub"] }, {}]
    [[.cast "Stab", .pick ["Swab Goblin"], .yes]] fun r => [("found", inHand r "Bear Cub" == 1), ("rest on the bottom", r.count .library "Opt" == 2)],
  t "Bushwhack: fight" [{ field := c "Fire Elemental" :: rainbow, hand := [c "Bushwhack"] }, { field := [c "Bear Cub"] }]
    [[.cast "Bushwhack", .pick ["mode 1"], .pick ["Fire Elemental"], .pick ["Bear Cub"]]] fun r => [("bear died", yard r "Bear Cub" == 1), ("took 2", (r.named .battlefield "Fire Elemental").any fun o => (r.game.obj o).damage == 2)],
  t "Dwynen" [{ field := [c "Dwynen, Gilt-Leaf Daen", c "Llanowar Elves"] }, {}]
    [[.attack ["Dwynen, Gilt-Leaf Daen", "Llanowar Elves"], .wait .endCombat]] fun r => [("gained 2", r.life 0 == 22), ("3 + 2", r.life 1 == 15)],
  t "Genesis Wave for 3" [{ field := lands 6 forest, hand := [c "Genesis Wave"], library := [c "Bear Cub", c "Opt", c "Serra Angel"] }, {}]
    [[.cast "Genesis Wave", .num 3, .pick ["Bear Cub"]]] fun r => [("bear", onField r "Bear Cub" == 1), ("graveyard", yard r "Opt" == 1 && yard r "Serra Angel" == 1)],
  t "Gnarlid Colony, kicked" [{ field := rainbow, hand := [c "Gnarlid Colony"] }, {}] [[.cast "Gnarlid Colony", .yes]] fun r => [("4/4", r.pt "Gnarlid Colony" == some (4, 4)), ("trample", r.has "Gnarlid Colony" .trample)],
  tt "Inspiring Call" [{ field := [c "Bear Cub", c "Swab Goblin"] ++ rainbow, hand := [c "Inspiring Call"] }, {}] (withCounters "Bear Cub" .p1p1 1)
    [[.cast "Inspiring Call"]] fun r => [("one card", r.handSize 0 == 1), ("bear only", r.has "Bear Cub" .indestructible && !r.has "Swab Goblin" .indestructible)],
  t "Mild-Mannered Librarian, once" [{ field := c "Mild-Mannered Librarian" :: rainbow }, {}] [[.use "Mild-Mannered Librarian"]]
    fun r => [("3/3", r.pt "Mild-Mannered Librarian" == some (3, 3)), ("not again", !(r.game.env.activatable 0).any fun (i, a) => i.key.obj == ((r.named .battlefield "Mild-Mannered Librarian").headD 0) && !a.isMana)],
  t "Scavenging Ooze" [{ field := c "Scavenging Ooze" :: rainbow, graveyard := [c "Bear Cub"] }, {}] [[.use "Scavenging Ooze", .pick ["Bear Cub"]]]
    fun r => [("3/3", r.pt "Scavenging Ooze" == some (3, 3)), ("life", r.life 0 == 21)],
  tt "Vivien's emblem" [{ field := [c "Vivien Reid", c "Bear Cub"] }, {}] (withCounters "Vivien Reid" .loyalty 8)
    [[.use "Vivien Reid" 1]] fun r => [("4/4", r.pt "Bear Cub" == some (4, 4)), ("indestructible", r.has "Bear Cub" .indestructible)],
  t "Wildwood Scourge for 3" [{ field := rainbow, hand := [c "Wildwood Scourge", c "Mossborn Hydra", c "Felidar Savior"] }, {}]
    [[.cast "Wildwood Scourge", .num 3]] fun r => [("3/3", r.pt "Wildwood Scourge" == some (3, 3))],
  t "Biogenic Upgrade" [{ field := [c "Bear Cub", c "Swab Goblin"] ++ rainbow, hand := [c "Biogenic Upgrade"] }, {}]
    [[.cast "Biogenic Upgrade", .pick ["Bear Cub", "Swab Goblin"], .num 1]] fun r => [("4/4", r.pt "Bear Cub" == some (4, 4)), ("6/6", r.pt "Swab Goblin" == some (6, 6))],
  tt "Ordeal of Nylea" [{ field := c "Bear Cub" :: rainbow, hand := [c "Ordeal of Nylea"] }, {}] (withCounters "Bear Cub" .p1p1 2)
    [[.cast "Ordeal of Nylea", .pick ["Bear Cub"], .resolve, .attack ["Bear Cub"], .pick ["Wastes", "Wastes"], .wait .endCombat]]
    fun r => [("sacrificed", yard r "Ordeal of Nylea" == 1), ("two lands", onField r "Wastes" == 2), ("5 damage", r.life 1 == 15)],
  t "Predator Ooze" [{ field := [c "Predator Ooze"] }, { field := [c "Healer's Hawk"] }]
    [[.attack ["Predator Ooze"], .wait .endCombat], [.block [("Healer's Hawk", "Predator Ooze")]]] fun r => [("1 + 1 + 1", r.pt "Predator Ooze" == some (3, 3))],
  t "Primal Might" [{ field := c "Bear Cub" :: rainbow, hand := [c "Primal Might"] }, { field := [c "Serra Angel"] }]
    [[.cast "Primal Might", .num 3, .pick ["Bear Cub"], .pick ["Serra Angel"]]] fun r => [("angel died", yard r "Serra Angel" == 1), ("5/5", r.pt "Bear Cub" == some (5, 5))],
  t "Venom Connoisseur: the second time" [{ field := [c "Venom Connoisseur", c "Bear Cub"] ++ rainbow, hand := [c "Llanowar Elves", c "Llanowar Elves"] }, {}]
    [[.cast "Llanowar Elves", .resolve, .cast "Llanowar Elves"]] fun r => [("everyone", r.has "Bear Cub" .deathtouch)],
  t "Venom Connoisseur: the first time" [{ field := [c "Venom Connoisseur", c "Bear Cub"] ++ rainbow, hand := [c "Llanowar Elves"] }, {}]
    [[.cast "Llanowar Elves"]] fun r => [("only itself", r.has "Venom Connoisseur" .deathtouch && !r.has "Bear Cub" .deathtouch)],
  t "Vizier of the Menagerie" [{ field := [c "Vizier of the Menagerie"] ++ lands 5 island, library := [c "Serra Angel"] }, {}]
    [[.cast "Serra Angel"]] fun r => [("cast with blue mana", onField r "Serra Angel" == 1)],
  t "Wildborn Preserver" [{ field := c "Wildborn Preserver" :: rainbow, hand := [c "Llanowar Elves"] }, {}]
    [[.cast "Llanowar Elves", .yes, .num 4]] fun r => [("6/6", r.pt "Wildborn Preserver" == some (6, 6))],
  t "Doubling Season and planeswalkers" [{ field := c "Doubling Season" :: rainbow, hand := [c "Ajani, Caller of the Pride"] }, {}]
    [[.cast "Ajani, Caller of the Pride"]] fun r => [("8", r.counters "Ajani, Caller of the Pride" .loyalty == 8)] ]

def goldTests : List Test := [
  t "Alesha" [{ field := [c "Alesha, Who Laughs at Fate"], graveyard := [c "Mindsparker", c "Serra Angel"] }, {}]
    [[.attack ["Alesha, Who Laughs at Fate"], .wait .endStep, .pick ["Mindsparker"], .wait .upkeep]] fun r => [("back", onField r "Mindsparker" == 1)],
  t "Elenda" [{ field := [c "Elenda, Saint of Dusk"], life := 30 }, {}] [[.wait .main2]] fun r => [("10/10", r.pt "Elenda, Saint of Dusk" == some (10, 10)), ("menace", r.has "Elenda, Saint of Dusk" .menace)],
  t "Fiendish Panda" [{ field := c "Fiendish Panda" :: rainbow, hand := [c "Bake into a Pie"], graveyard := [c "Mindsparker"] }, {}]
    [[.cast "Bake into a Pie", .pick ["Fiendish Panda"], .pick ["Mindsparker"]]] fun r => [("back", onField r "Mindsparker" == 1)],
  t "Koma" [{ field := [c "Koma, World-Eater"] }, {}] [[.attack ["Koma, World-Eater"], .wait .endCombat]] fun r => [("coils", onField r "Koma's Coil" == 4)],
  t "Kykar blinks" [{ field := [c "Kykar, Zephyr Awakener", c "Cloudblazer"] ++ rainbow, hand := [c "Opt"] }, {}]
    [[.cast "Opt", .pick ["mode 0"], .pick ["Cloudblazer"], .resolve, .wait .upkeep]] fun r => [("came back", onField r "Cloudblazer" == 1), ("again", r.life 0 == 22)],
  t "Niv-Mizzet" [{ field := c "Niv-Mizzet, Visionary" :: rainbow, hand := [c "Boltwave"] }, {}] [[.cast "Boltwave"]] fun r => [("three cards", r.handSize 0 == 3)],
  t "Perforating Artist: discard instead" [{ field := [c "Perforating Artist"] }, { hand := [c "Opt"] }]
    [[.attack ["Perforating Artist"], .wait .upkeep], [.yes, .pick ["mode 1"], .wait .upkeep]] fun r => [("kept their life", r.life 1 == 17), ("discarded", yard r "Opt" == 1)],
  tt "Zimone doubles counters" [{ field := [c "Zimone, Paradox Sculptor", c "Bear Cub"] ++ rainbow }, {}] (withCounters "Bear Cub" .p1p1 3)
    [[.use "Zimone, Paradox Sculptor", .pick ["Bear Cub"]]] fun r => [("six", r.counters "Bear Cub" .p1p1 == 6)],
  t "Banner of Kinship" [{ field := [c "Llanowar Elves", c "Druid of the Cowl", c "Bear Cub"] ++ rainbow, hand := [c "Banner of Kinship"] }, {}]
    [[.cast "Banner of Kinship", .pick ["Elf"]]] fun r => [("+2/+2", r.pt "Llanowar Elves" == some (3, 3)), ("bear", r.pt "Bear Cub" == some (2, 2))],
  t "Fishing Pole" [{ field := [c "Fishing Pole", c "Bear Cub"] ++ lands 4 island }, {}]
    [[.use "Fishing Pole", .pick ["Bear Cub"], .resolve, .use "Bear Cub", .resolve, .wait .upkeep true]] fun r => [("fish", onField r "Fish" == 1), ("bait used", r.counters "Fishing Pole" (.named "bait") == 0)],
  t "Ravenous Amulet" [{ field := [c "Ravenous Amulet", c "Bear Cub", c "Swamp"] }, {}] [[.use "Ravenous Amulet"]]
    fun r => [("drew", r.handSize 0 == 1), ("counter", r.counters "Ravenous Amulet" (.named "soul") == 1)],
  t "Soulstone Sanctuary" [{ field := c "Soulstone Sanctuary" :: lands 4 swamp }, {}]
    [[.use "Soulstone Sanctuary", .resolve, .attack ["Soulstone Sanctuary"], .wait .endCombat]] fun r => [("3 damage", r.life 1 == 17), ("untapped", !r.tapped "Soulstone Sanctuary")],
  t "Consuming Aberration" [{ field := c "Consuming Aberration" :: rainbow, hand := [c "Opt"] }, { graveyard := [c "Opt"], library := [c "Bear Cub", c "Forest", c "Opt"] }]
    [[.cast "Opt"]] fun r => [("3/3", r.pt "Consuming Aberration" == some (3, 3))],
  t "Muldrotha: one of each type" [{ field := c "Muldrotha, the Gravetide" :: rainbow, graveyard := [c "Bear Cub", c "Swab Goblin", c "Goldvein Pick", c "Forest"] }, {}]
    [[.play "Forest", .cast "Bear Cub", .resolve, .cast "Goldvein Pick"]]
    fun r => [("three played", onField r "Bear Cub" == 1 && onField r "Goldvein Pick" == 1), ("not a second creature", !(r.game.env.actions 0).any fun a => match a with | .cast o _ => nameOf r.game o == "Swab Goblin" | _ => false)],
  t "Progenitus is shuffled away" [{ field := c "Progenitus" :: rainbow, hand := [c "Day of Judgment"] }, {}] [[.cast "Day of Judgment"]] fun r => [("in library", r.count .library "Progenitus" == 1)],
  t "Thousand-Year Storm" [{ field := c "Thousand-Year Storm" :: rainbow, hand := [c "Opt", c "Boltwave"] }, {}] [[.cast "Opt", .resolve, .cast "Boltwave"]] fun r => [("two bolts", r.life 1 == 14)],
  t "Aurelia" [{ field := [c "Aurelia, the Warleader"] }, {}] [[.attack ["Aurelia, the Warleader"], .attack ["Aurelia, the Warleader"], .wait .main2]] fun r => [("two combats", r.life 1 == 14)],
  t "Ayli" [{ field := [c "Ayli, Eternal Pilgrim", c "Aegis Turtle"] ++ rainbow }, {}] [[.use "Ayli, Eternal Pilgrim"]] fun r => [("gained 5", r.life 0 == 25)],
  t "Deadly Brew" [{ field := c "Bear Cub" :: rainbow, hand := [c "Deadly Brew"], graveyard := [c "Serra Angel"] }, { field := [c "Swab Goblin"] }]
    [[.cast "Deadly Brew", .pick ["Serra Angel"]]] fun r => [("both sacrificed", yard r "Bear Cub" == 1 && yard r "Swab Goblin" == 1), ("angel", inHand r "Serra Angel" == 1)],
  t "Dryad Militant" [{ field := c "Dryad Militant" :: rainbow, hand := [c "Opt"] }, {}] [[.cast "Opt"]] fun r => [("exiled", exiled r "Opt" == 1)],
  t "Enigma Drake" [{ field := [c "Enigma Drake"], graveyard := [c "Opt", c "Boltwave", c "Bear Cub"] }, {}] [[.wait .main1]] fun r => [("2/4", r.pt "Enigma Drake" == some (2, 4))],
  t "Garna" [{ field := [c "Garna, Bloodfist of Keld", c "Bear Cub"] ++ rainbow, hand := [c "Stab"] }, {}] [[.cast "Stab", .pick ["Bear Cub"]]] fun r => [("1 damage", r.life 1 == 19), ("no card", r.handSize 0 == 0)],
  t "Garna, attacking" [{ field := [c "Garna, Bloodfist of Keld", c "Bear Cub"] ++ rainbow, hand := [c "Stab"] }, {}]
    [[.attack ["Bear Cub"], .wait .declareAttackers, .cast "Stab", .pick ["Bear Cub"], .wait .endCombat]] fun r => [("a card", r.handSize 0 == 1), ("no damage", r.life 1 == 20)],
  t "Halana and Alena" [{ field := [c "Halana and Alena, Partners", c "Bear Cub"] }, {}] [[.pick ["Bear Cub"], .wait .endCombat]] fun r => [("4/4", r.pt "Bear Cub" == some (4, 4))],
  t "Maelstrom Pulse" [{ field := c "Bear Cub" :: rainbow, hand := [c "Maelstrom Pulse"] }, { field := [c "Bear Cub", c "Bear Cub", c "Swab Goblin"] }]
    [[.cast "Maelstrom Pulse", .pick ["Bear Cub"]]] fun r => [("three bears", yard r "Bear Cub" == 3), ("goblin", onField r "Swab Goblin" == 1)],
  t "Ovika" [{ field := c "Ovika, Enigma Goliath" :: rainbow, hand := [c "Quick Study"] }, {}] [[.cast "Quick Study"]] fun r => [("three goblins", onField r "Phyrexian Goblin" == 3), ("haste", r.has "Phyrexian Goblin" .haste)],
  t "Prime Speaker Zegana" [{ field := c "Serra Angel" :: rainbow, hand := [c "Prime Speaker Zegana"] }, {}] [[.cast "Prime Speaker Zegana"]] fun r => [("5/5", r.pt "Prime Speaker Zegana" == some (5, 5)), ("five cards", r.handSize 0 == 5)],
  t "Savage Ventmaw's mana lasts" [{ field := [c "Savage Ventmaw"], hand := [c "Fire Elemental"] }, {}]
    [[.attack ["Savage Ventmaw"], .wait .main2, .cast "Fire Elemental"]] fun r => [("cast in main 2", onField r "Fire Elemental" == 1)],
  t "Teach by Example" [{ field := rainbow, hand := [c "Teach by Example", c "Boltwave"] }, {}] [[.cast "Teach by Example", .resolve, .cast "Boltwave"]] fun r => [("copied", r.life 1 == 14)],
  t "Trygon Predator" [{ field := [c "Trygon Predator"] }, { field := [c "Goldvein Pick"] }] [[.attack ["Trygon Predator"], .yes, .wait .endCombat]] fun r => [("destroyed", yard r "Goldvein Pick" == 1)],
  t "Wilt-Leaf Liege discarded" [{ field := rainbow, hand := [c "Duress", c "Burglar Rat"] }, { hand := [c "Wilt-Leaf Liege"] }] [[.cast "Burglar Rat"]] fun r => [("enters instead", r.count .battlefield "Wilt-Leaf Liege" (some 1) == 1)],
  t "Boros Charm" [{ field := [c "Bear Cub"] ++ rainbow, hand := [c "Boros Charm"] }, {}] [[.cast "Boros Charm", .pick ["mode 2"], .pick ["Bear Cub"], .resolve, .attack ["Bear Cub"], .wait .endCombat]] fun r => [("double strike", r.life 1 == 16)],
  t "Swiftblade Vindicator" [{ field := [c "Swiftblade Vindicator"] }, {}] [[.attack ["Swiftblade Vindicator"], .wait .endCombat]] fun r => [("2", r.life 1 == 18)] ]

def artifactTests : List Test := [
  t "Darksteel Colossus" [{ field := rainbow, hand := [c "Darksteel Colossus", c "Thrill of Possibility"] }, {}] [[.cast "Thrill of Possibility"]] fun r => [("shuffled away", r.count .library "Darksteel Colossus" + inHand r "Darksteel Colossus" == 1), ("discarded", r.handSize 0 == 2), ("not in graveyard", yard r "Darksteel Colossus" == 0)],
  t "Gate Colossus" [{ graveyard := [c "Gate Colossus"], hand := [c "Azorius Guildgate"] }, {}] [[.play "Azorius Guildgate", .yes]] fun r => [("on top", (r.game.player 0).library.head?.any fun o => (r.game.obj o).card.name == "Gate Colossus")],
  tt "Mazemind Tome" [{ field := c "Mazemind Tome" :: rainbow }, {}] (withCounters "Mazemind Tome" (.named "page") 3) [[.use "Mazemind Tome" 1]] fun r => [("drew", r.handSize 0 == 1), ("exiled", exiled r "Mazemind Tome" == 1), ("4 life", r.life 0 == 24)],
  t "Pyromancer's Goggles" [{ field := [c "Pyromancer's Goggles"], hand := [c "Boltwave"] }, {}] [[.cast "Boltwave"]] fun r => [("copied", r.life 1 == 14)],
  t "Ramos" [{ field := c "Ramos, Dragon Engine" :: rainbow, hand := [c "Koma, World-Eater"] }, {}] [[.cast "Koma, World-Eater"]] fun r => [("two colors", r.counters "Ramos, Dragon Engine" .p1p1 == 2)],
  t "Sorcerous Spyglass" [{ field := [c "Vampire Neonate"] ++ rainbow, hand := [c "Sorcerous Spyglass"] }, {}] [[.cast "Sorcerous Spyglass", .pick ["Vampire Neonate"]]]
    fun r => [("can't be used", !(r.game.env.activatable 0).any fun (i, _) => (r.named .battlefield "Vampire Neonate").contains i.key.obj)],
  t "Steel Hellkite" [{ field := c "Steel Hellkite" :: rainbow }, { field := [c "Bear Cub", c "Swab Goblin", c "Savannah Lions"] }]
    [[.attack ["Steel Hellkite"], .wait .endCombat, .use "Steel Hellkite" 1, .num 2]] fun r => [("only mana value 2", yard r "Bear Cub" == 1 && yard r "Swab Goblin" == 1 && onField r "Savannah Lions" == 1)],
  t "Crawling Barrens" [{ field := c "Crawling Barrens" :: lands 4 swamp }, {}] [[.use "Crawling Barrens", .yes, .resolve, .attack ["Crawling Barrens"], .wait .endCombat]] fun r => [("2 damage", r.life 1 == 18)],
  t "Demolition Field" [{ field := c "Demolition Field" :: lands 2 swamp }, { field := [c "Rogue's Passage"] }]
    [[.use "Demolition Field", .pick ["Rogue's Passage"], .yes, .pick ["Wastes"]], [.yes, .pick ["Wastes"]]] fun r => [("destroyed", yard r "Rogue's Passage" == 1), ("each found one", r.count .battlefield "Wastes" (some 0) == 1 && r.count .battlefield "Wastes" (some 1) == 1)],
  t "Adaptive Automaton" [{ field := c "Bear Cub" :: rainbow, hand := [c "Adaptive Automaton"] }, {}] [[.cast "Adaptive Automaton", .pick ["Bear"]]] fun r => [("3/3", r.pt "Bear Cub" == some (3, 3)), ("not itself", r.pt "Adaptive Automaton" == some (2, 2))],
  t "Maze's End" [{ field := [c "Maze's End", c "Azorius Guildgate", c "Boros Guildgate", c "Dimir Guildgate", c "Golgari Guildgate", c "Gruul Guildgate", c "Izzet Guildgate", c "Orzhov Guildgate", c "Rakdos Guildgate", c "Selesnya Guildgate"] , library := [c "Simic Guildgate"] }, {}]
    [[.use "Maze's End", .pick ["Simic Guildgate"]]] fun r => [("won", r.won 0)],
  t "Carnelian Orb gives haste" [{ field := c "Carnelian Orb of Dragonkind" :: lands 2 mountain, hand := [c "Firespitter Whelp"] }, {}]
    [[.cast "Firespitter Whelp", .resolve, .attack ["Firespitter Whelp"], .wait .endCombat]] fun r => [("2 damage", r.life 1 == 18)],
  t "Secluded Courtyard" [{ field := [c "Forest"], hand := [c "Secluded Courtyard", c "Bear Cub"] }, {}] [[.play "Secluded Courtyard", .pick ["Bear"], .cast "Bear Cub"]] fun r => [("cast", onField r "Bear Cub" == 1)],
  t "Evolving Wilds" [{ field := [c "Evolving Wilds"] }, {}] [[.use "Evolving Wilds", .pick ["Wastes"]]] fun r => [("land, tapped", r.tapped "Wastes"), ("sacrificed", yard r "Evolving Wilds" == 1)],
  t "Adventuring Gear" [{ field := [c "Adventuring Gear", c "Bear Cub", c "Forest"], hand := [c "Forest"] }, {}] [[.use "Adventuring Gear", .resolve, .play "Forest"]] fun r => [("4/4", r.pt "Bear Cub" == some (4, 4))],
  t "Uncharted Haven" [{ hand := [c "Uncharted Haven"] }, {}] [[.play "Uncharted Haven", .pick ["red"]]] fun r => [("tapped", r.tapped "Uncharted Haven")],
  { name := "Leyline Axe begins the game on the battlefield"
    start := fun _ =>
      Game.start [(List.replicate 40 (c "Leyline Axe"), []), (List.replicate 40 (c "Forest"), [])]
    script := [[.no, .pick ["Leyline Axe"], .wait .upkeep], [.no, .wait .upkeep]]
    checks := fun r => [("on the battlefield", onField r "Leyline Axe" == 1), ("six cards or more in hand", r.handSize 0 ≥ 6)] } ]

def cardTests : List Test :=
  whiteTests ++ blueTests ++ blackTests ++ redTests ++ greenTests ++ goldTests ++ artifactTests

end MTG.Test
