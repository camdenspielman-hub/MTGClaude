import MTG.Cards.Prelude
import MTG.Commander

/-!
# Cards that have rules of their own

Each of these cards is the only one, or one of very few, that a section of the rules is about.
-/

namespace MTG.Cards
open Filter

/-- The names originally printed in Arabian Nights. -/
@[cr "206.3" "206.3a"]
def arabianNights : List String := [
  "Abu Ja'far", "Aladdin", "Aladdin's Lamp", "Aladdin's Ring", "Ali Baba", "Ali from Cairo", "Army of Allah",
  "Bazaar of Baghdad", "Bird Maiden", "Bottle of Suleiman", "Brass Man", "Camel", "City in a Bottle",
  "City of Brass", "Cuombajj Witches", "Cyclone", "Dancing Scimitar", "Dandân", "Desert", "Desert Nomads",
  "Desert Twister", "Diamond Valley", "Drop of Honey", "Ebony Horse", "Elephant Graveyard", "El-Hajjâj",
  "Erg Raiders", "Erhnam Djinn", "Eye for an Eye", "Fishliver Oil", "Flying Carpet", "Flying Men",
  "Ghazbán Ogre", "Giant Tortoise", "Guardian Beast", "Hasran Ogress", "Hurr Jackal", "Ifh-Biff Efreet",
  "Island Fish Jasconius", "Island of Wak-Wak", "Jandor's Ring", "Jandor's Saddlebags", "Jeweled Bird",
  "Jihad", "Junún Efreet", "Juzám Djinn", "Khabál Ghoul", "King Suleiman", "Kird Ape",
  "Library of Alexandria", "Magnetic Mountain", "Merchant Ship", "Metamorphosis", "Mijae Djinn",
  "Moorish Cavalry", "Nafs Asp", "Oasis", "Old Man of the Sea", "Oubliette", "Piety", "Pyramids",
  "Repentant Blacksmith", "Ring of Ma'rûf", "Rukh Egg", "Sandals of Abdallah", "Sandstorm", "Serendib Djinn",
  "Serendib Efreet", "Shahrazad", "Sindbad", "Singing Tree", "Sorceress Queen", "Stone-Throwing Devils",
  "Unstable Mutation", "War Elephant", "Wyluli Wolf", "Ydwen Efreet"]

/-- The names originally printed in Antiquities. -/
@[cr "206.3" "206.3b"]
def antiquities : List String := [
  "Amulet of Kroog", "Argivian Archaeologist", "Argivian Blacksmith", "Argothian Pixies",
  "Argothian Treefolk", "Armageddon Clock", "Artifact Blast", "Artifact Possession", "Artifact Ward",
  "Ashnod's Altar", "Ashnod's Battle Gear", "Ashnod's Transmogrant", "Atog", "Battering Ram",
  "Bronze Tablet", "Candelabra of Tawnos", "Circle of Protection: Artifacts", "Citanul Druid", "Clay Statue",
  "Clockwork Avian", "Colossus of Sardia", "Coral Helm", "Crumble", "Cursed Rack", "Damping Field",
  "Detonate", "Drafna's Restoration", "Dragon Engine", "Dwarven Weaponsmith", "Energy Flux", "Feldon's Cane",
  "Gaea's Avenger", "Gate to Phyrexia", "Goblin Artisans", "Golgothian Sylex", "Grapeshot Catapult",
  "Haunting Wind", "Hurkyl's Recall", "Ivory Tower", "Jalum Tome", "Martyrs of Korlis", "Mightstone",
  "Millstone", "Mishra's Factory", "Mishra's War Machine", "Mishra's Workshop", "Obelisk of Undoing",
  "Onulet", "Orcish Mechanics", "Ornithopter", "Phyrexian Gremlins", "Power Artifact", "Powerleech",
  "Priest of Yawgmoth", "Primal Clay", "The Rack", "Rakalite", "Reconstruction", "Reverse Polarity",
  "Rocket Launcher", "Sage of Lat-Nam", "Shapeshifter", "Shatterstorm", "Staff of Zegon", "Strip Mine",
  "Su-Chi", "Tablet of Epityr", "Tawnos's Coffin", "Tawnos's Wand", "Tawnos's Weaponry", "Tetravus",
  "Titania's Song", "Transmute Artifact", "Triskelion", "Urza's Avenger", "Urza's Chalice", "Urza's Mine",
  "Urza's Miter", "Urza's Power Plant", "Urza's Tower", "Wall of Spears", "Weakstone", "Xenic Poltergeist",
  "Yawgmoth Demon", "Yotian Soldier"]

/-- The names originally printed in Homelands. -/
@[cr "206.3" "206.3c"]
def homelands : List String := [
  "Abbey Gargoyles", "Abbey Matron", "Aether Storm", "Aliban's Tower", "Ambush", "Ambush Party",
  "Anaba Ancestor", "Anaba Bodyguard", "Anaba Shaman", "Anaba Spirit Crafter", "An-Havva Constable",
  "An-Havva Inn", "An-Havva Township", "An-Zerrin Ruins", "Apocalypse Chime", "Autumn Willow", "Aysen Abbey",
  "Aysen Bureaucrats", "Aysen Crusader", "Aysen Highway", "Baki's Curse", "Baron Sengir", "Beast Walkers",
  "Black Carriage", "Broken Visage", "Carapace", "Castle Sengir", "Cemetery Gate", "Chain Stasis",
  "Chandler", "Clockwork Gnomes", "Clockwork Steed", "Clockwork Swarm", "Coral Reef", "Dark Maze",
  "Daughter of Autumn", "Death Speakers", "Didgeridoo", "Drudge Spell", "Dry Spell", "Dwarven Pony",
  "Dwarven Sea Clan", "Dwarven Trader", "Ebony Rhino", "Eron the Relentless", "Evaporate", "Faerie Noble",
  "Feast of the Unicorn", "Feroz's Ban", "Folk of An-Havva", "Forget", "Funeral March", "Ghost Hounds",
  "Giant Albatross", "Giant Oyster", "Grandmother Sengir", "Greater Werewolf", "Hazduhr the Abbot",
  "Headstone", "Heart Wolf", "Hungry Mist", "Ihsan's Shade", "Irini Sengir", "Ironclaw Curse", "Jinx",
  "Joven", "Joven's Ferrets", "Joven's Tools", "Koskun Falls", "Koskun Keep", "Labyrinth Minotaur",
  "Leaping Lizard", "Leeches", "Mammoth Harness", "Marjhan", "Memory Lapse", "Merchant Scroll",
  "Mesa Falcon", "Mystic Decree", "Narwhal", "Orcish Mine", "Primal Order", "Prophecy", "Rashka the Slayer",
  "Reef Pirates", "Renewal", "Retribution", "Reveka, Wizard Savant", "Root Spider", "Roots", "Roterothopter",
  "Rysorian Badger", "Samite Alchemist", "Sea Sprite", "Sea Troll", "Sengir Autocrat", "Sengir Bats",
  "Serra Aviary", "Serra Bestiary", "Serra Inquisitors", "Serra Paladin", "Serrated Arrows", "Shrink",
  "Soraya the Falconer", "Spectral Bears", "Timmerian Fiends", "Torture", "Trade Caravan", "Truce",
  "Veldrane of Sengir", "Wall of Kelp", "Willow Faerie", "Willow Priestess", "Winter Sky", "Wizards' School"]

private def originally (names : List String) : Filter := .namedAmong names &&& ~~~.token

@[cr "206.3a"]
def cityInABottle : Card := card "City in a Bottle" [.generic 2] { types := [.artifact] } [
  -- a permanent of its own name leaves when another one arrives; it never affects itself
  .triggered { event := .state (.cmp (countField (originally arabianNights &&& other)) .ge 1)
               body := Body.of (.sacrificeThose (field (originally arabianNights &&& other))) },
  static (.player .each (.cantCast (.namedAmong arabianNights))),
  static (.player .each (.cantPlayLand (.namedAmong arabianNights)))]

@[cr "206.3b"]
def golgothianSylex : Card := card "Golgothian Sylex" [.generic 4] { types := [.artifact] } [
  act [.mana [.generic 1], .tap] (.sacrificeThose (field (originally antiquities)))]

@[cr "206.3c"]
def apocalypseChime : Card := card "Apocalypse Chime" [.generic 2] { types := [.artifact] } [
  act [.mana [.generic 2], .tap, .sacrificeSelf] (.destroy (field (originally homelands)) (noRegen := true))]

/-- Cryptic Spires with the two colors that were circled while the deck was made. -/
@[cr "207.5"]
def crypticSpires (a b : Color) : Card := land "Cryptic Spires" { types := [.land] } [
  static (.replacement (.entersTapped .self)),
  act [.tap] (.addMana (.oneOf [.color a, .color b]))]

@[cr "104.6" "728.1"]
def karnLiberated : Card := planeswalker "Karn Liberated" [.generic 7]
  { types := [.planeswalker], supertypes := [.legendary], subtypes := [.planeswalker .karn] } 6 [
  loyalty 4 (.as (.target 0) (.oneOf (.all .hand .owned) >> .exile (.ref .it))) [{ players := some .each }],
  loyalty (-3) (.exile (.ref (.target 0))) [tgt .any],
  loyalty (-14) (.restartGame (.only (.ref .linked) (.permanentCard &&& ~~~(.subtype (.enchantment .aura))))
    (.putOnto (.ref .it) { underYou := true }))]

@[cr "730.1"]
def shahrazad : Card := card "Shahrazad" [.colored .white, .colored .white] { types := [.sorcery] } [
  spell (.playSubgame (.eachPlayer .losers (.loseLife .current (.half true (.life .current)))))]

end MTG.Cards
