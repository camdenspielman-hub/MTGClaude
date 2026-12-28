import MTG.Test.HOB.Common

/-!
# Scenarios for The Hobbit: official rulings

What an effect still knows when an object is gone, what counts for the whole turn, what happens at the
same time, and what a card is outside the battlefield.
-/

namespace MTG.Test.HOB
open MTG.Cards

/-- The power of a card outside the battlefield. -/
private def powerIn (r : Result) (z : ZoneKind) (n : String) : Option Int :=
  (r.named z n).head?.bind fun o => (r.game.env.chars o).power
private def legendary (r : Result) (n : String) : Bool :=
  (r.named .battlefield n).any fun o => (r.game.env.chars o).isLegendary

private def white : List Test := [
  p "Ruling: Bilbo's Gambit without its target gives no gift" { hand := ["Opt", "Bilbo's Gambit"], theirHand := ["Cancel"] } [.cast "Opt", .cast "Bilbo's Gambit", .yes, .pick ["Opt"]]
    (fun r => [onField r "Treasure" == 0, yard r "Opt" == 1, yard r "Bilbo's Gambit" == 1]) [.cast "Cancel", .pick ["Opt"]],
  p "Ruling: Celebrate the Mountain-king is gone before it exiles" { hand := ["Celebrate the Mountain-king"], theirs := ["Bear Cub"], theirHand := ["Disenchant"] } [.cast "Celebrate the Mountain-king", .pick ["Bear Cub"]]
    (fun r => [theirs r "Bear Cub" == 1, yard r "Celebrate the Mountain-king" == 1]) [.once "Celebrate the Mountain-king", .cast "Disenchant", .pick ["Celebrate the Mountain-king"]],
  p "Ruling: Celebrate the Mountain-king and a token" { hand := ["Celebrate the Mountain-king", "Disenchant"], theirHand := ["Dragon Fodder"] }
    (nextMain ++ [.cast "Celebrate the Mountain-king", .pick ["Goblin"], .pick ["Wastes"], .resolve, .cast "Disenchant", .pick ["Celebrate the Mountain-king"]])
    (fun r => [theirs r "Goblin" == 1, yard r "Celebrate the Mountain-king" == 1]) [.wait .main1 true, .cast "Dragon Fodder"],
  p "Ruling: Dáin and an attack on a planeswalker" { field := ["Dáin, Lord of the Iron Hills", "Kaito, Cunning Infiltrator"] ++ tale, theirs := ["Bear Cub"], noLands := true } [.wait .endStep, .wait .endCombat]
    (fun r => [r.life 0 == 20, r.counters "Kaito, Cunning Infiltrator" .loyalty == 1]) [.wait .main1 true, .attack ["Bear Cub attacks Kaito, Cunning Infiltrator"]]
    (fix := withCounters "Kaito, Cunning Infiltrator" .loyalty 3),
  -- a token returned to a hand still was returned (111.8)
  p "Ruling: The Eagles Are Coming! counts tokens" { field := ["Bear Cub", "Plains"], hand := ["Dragon Fodder", "The Eagles Are Coming!"] }
    [.cast "Dragon Fodder", .resolve, .cast "The Eagles Are Coming!", .yes, .pick ["Goblin", "Goblin", "Bear Cub"], .wait .upkeep] fun r => [yours r "Bird Soldier" == 3, r.handSize 0 == 1],
  p "Ruling: The Eagles Are Coming! for nobody" { hand := ["The Eagles Are Coming!"] } [.cast "The Eagles Are Coming!", .yes, .wait .upkeep] fun r => [onField r "Bird Soldier" == 0],
  p "Ruling: Esgaroth Garrison in a graveyard" { field := ["Bear Cub", "Savannah Lions"], yard := ["Esgaroth Garrison"], theirs := ["Bear Cub"] } [.resolve] fun r => [powerIn r .graveyard "Esgaroth Garrison" == some 2],
  p "Ruling: Moment of Glory with flashback is countered" { field := ["Bear Cub"], yard := ["Moment of Glory"], theirHand := ["Cancel"] } [.cast "Moment of Glory", .pick ["Bear Cub"]]
    (fun r => [exiled r "Moment of Glory" == 1, r.pt "Bear Cub" == some (2, 2)]) [.cast "Cancel", .pick ["Moment of Glory"]],
  -- what was cast before The Queen arrived counts too
  p "Ruling: The Queen of Dale comes too late" { hand := ["The Queen of Dale"], library := ["Opt", "Opt"], theirHand := ["Opt", "Think Twice"] } [.cast "The Queen of Dale"]
    (fun r => [onField r "Human Soldier" == 0, onField r "The Queen of Dale" == 1, r.handSize 1 == 2]) [.cast "Opt", .once "The Queen of Dale", .resolve, .cast "Think Twice"],
  p "Ruling: Settle the Wreckage doesn't target creatures" { hand := ["Settle the Wreckage"], theirs := ["Gigantic Big Bear", "Bear Cub"] }
    [.wait .endStep, .wait .declareAttackers, .cast "Settle the Wreckage", .pick ["player 1"], .wait .endCombat]
    (fun r => [exiled r "Gigantic Big Bear" == 1, exiled r "Bear Cub" == 1, landCount r 1 == 16]) [.wait .main1 true, .attack ["Gigantic Big Bear", "Bear Cub"], .yes, .pick ["Wastes"]],
  -- stories
  p "Ruling: an enduring story stays" { field := "Ori, Keeper of Songs" :: tale, hand := ["Disenchant", "Broken Wings"] }
    [.cast "Disenchant", .pick ["Thrór's Map"], .resolve, .cast "Broken Wings", .pick ["Key to the Side-Door"]] fun r => [hasStory r, r.pt "Ori, Keeper of Songs" == some (4, 3)],
  p "Ruling: no story without a storied permanent" { field := "Well-Worn Spatula" :: tale, hand := ["Disenchant", "Broken Wings", "Ori, Keeper of Songs"] }
    [.cast "Disenchant", .pick ["Thrór's Map"], .resolve, .cast "Broken Wings", .pick ["Key to the Side-Door"], .resolve, .cast "Ori, Keeper of Songs"]
    fun r => [!hasStory r, r.pt "Ori, Keeper of Songs" == some (3, 3)],
  p "Ruling: the third permanent leaves at once" { field := ["Ori, Keeper of Songs", "Thrór's Map"], hand := ["Thrór's Map"] } [.cast "Thrór's Map"] fun r => [hasStory r, onField r "Thrór's Map" == 1]]

private def blue : List Test := [
  p "Ruling: Bilbo, Thief in the Night, and an adventure" { field := ["Bilbo, Thief in the Night"], yard := ["Bilbo Baggins, Burglar"] }
    [.attack ["Bilbo, Thief in the Night"], .pick ["Bilbo Baggins, Burglar"], .wait .main2, .cast "Bilbo Baggins, Burglar"] fun r => [onField r "Bilbo Baggins, Burglar" == 1, tappedLands r == 3],
  p "Ruling: Bilbo, Thief in the Night, and a countered adventure" { field := ["Bilbo, Thief in the Night"], yard := ["Bilbo Baggins, Burglar"], theirHand := ["Cancel"] }
    [.attack ["Bilbo, Thief in the Night"], .pick ["Bilbo Baggins, Burglar"], .wait .main2, .cast "Bilbo Baggins, Burglar"]
    (fun r => [exiled r "Bilbo Baggins, Burglar" == 1]) [.cast "Cancel", .pick ["Take a Glance"]] |> impossible,
  p "Ruling: Elrond and a mana ability" { field := ["Elrond, Moon-Reader", "Llanowar Elves"], theirs := ["Llanowar Elves"] } [.special "use Llanowar Elves"] fun r => [r.handSize 0 == 1, floating r == 1],
  p "Ruling: Elrond and a creature card in a graveyard" { field := ["Elrond, Moon-Reader", "Key to the Side-Door"], yard := ["Gollum the Abandoned"] } [.use "Gollum the Abandoned"]
    fun r => [inHand r "Gollum the Abandoned" == 1, r.handSize 0 == 1],
  p "Ruling: Elrond exiles a token" { field := ["Elrond, Moon-Reader", "Bear Cub"], hand := ["Dragon Fodder"] } [.cast "Dragon Fodder", .resolve, .use "Elrond, Moon-Reader", .pick ["Goblin", "Bear Cub"], .wait .endStep]
    fun r => [yours r "Goblin" == 1, yours r "Bear Cub" == 1],
  p "Ruling: Elrond exiles an equipped creature" { field := ["Elrond, Moon-Reader", "Bear Cub", "Well-Worn Spatula"] }
    [.use "Well-Worn Spatula", .pick ["Bear Cub"], .resolve, .use "Elrond, Moon-Reader", .pick ["Bear Cub"], .wait .endStep] fun r => [r.pt "Bear Cub" == some (2, 2), !on r "Well-Worn Spatula" "Bear Cub"],
  p "Ruling: Elvenking's Harper after blocks" { field := ["Elvenking's Harper", "Bear Cub"], theirs := ["Serra Angel"] }
    [.attack ["Bear Cub"], .wait .declareBlockers, .use "Elvenking's Harper", .pick ["Bear Cub"], .wait .endCombat] (fun r => [r.life 1 == 20, yard r "Bear Cub" == 1, tappedLands r == 5]) [.block [("Serra Angel", "Bear Cub")]],
  p "Ruling: Great Gilded Boat stays at home" { field := ["Great Gilded Boat", "Bear Cub"], library := ["Opt"] } [.attack ["Bear Cub"], .wait .endCombat] fun r => [onField r "Human Soldier" == 1, r.life 1 == 18],
  p "Ruling: Lakeshore Apothecary arrives between two cards" { hand := ["Opt", "Lakeshore Apothecary", "Opt"] } [.cast "Opt", .resolve, .cast "Lakeshore Apothecary", .resolve, .cast "Opt"] fun r => [r.pt "Lakeshore Apothecary" == some (2, 3)],
  p "Ruling: Lakeshore Apothecary arrives after two cards" { hand := ["Quick Study", "Lakeshore Apothecary", "Opt"] } [.cast "Quick Study", .resolve, .cast "Lakeshore Apothecary", .resolve, .cast "Opt"]
    fun r => [r.pt "Lakeshore Apothecary" == some (1, 2)],
  p "Ruling: Gone Fishing returns things to their owners" { field := ["Bear Cub"], hand := ["Bilbo, Luckwearer", "Lake-town Mariners"], theirs := ["Serra Angel"] }
    [.cast "Bilbo, Luckwearer" 1, .pick ["Bear Cub"], .pick ["Serra Angel"], .resolve, .cast "Lake-town Mariners" 1, .pick ["Serra Angel", "Forest"], .resolve]
    fun r => [theirs r "Serra Angel" == 1, theirs r "Bear Cub" == 1, yours r "Forest" == 3],
  p "Ruling: The Lord of the Eagles still costs blue mana" { field := ["Serra Angel", "Serra Angel", "Serra Angel"], hand := ["The Lord of the Eagles"] } [.cast "The Lord of the Eagles"] fun r => [tappedLands r == 2],
  p "Ruling: Mirkwood Meditator is damaged" { field := ["Mirkwood Meditator"], hand := ["Seismic Rupture", "Forest"] } [.cast "Seismic Rupture", .resolve, .play "Forest", .yes] fun r => [yard r "Mirkwood Meditator" == 1],
  p "Ruling: Mirkwood Meditator and a counter" { field := ["Mirkwood Meditator"], hand := ["Forest"] } [.play "Forest", .yes] (fun r => [r.pt "Mirkwood Meditator" == some (5, 3)]) (fix := withCounters "Mirkwood Meditator" .p1p1 1),
  p "Ruling: Riddles in the Dark, four cards or none" { hand := ["Riddles in the Dark"], library := ["Bear Cub", "Opt", "Forest", "Stab"] } [.cast "Riddles in the Dark", .pick ["Bear Cub", "Opt", "Forest", "Stab"]]
    fun r => [r.handSize 0 + yardSize r 0 == 5, r.handSize 0 == 4 || r.handSize 0 == 0],
  p "Ruling: Thranduil's Decree and a spell with X" { hand := ["Wildwood Scourge", "Thranduil's Decree"] } [.cast "Wildwood Scourge", .num 3, .cast "Thranduil's Decree", .pick ["Wildwood Scourge"], .resolve, .cast "Wildwood Scourge"]
    fun r => [yard r "Wildwood Scourge" == 1, tappedLands r == 10],
  p "Ruling: Thranduil's Decree doesn't change the timing" { hand := ["Bear Cub", "Thranduil's Decree"] } [.cast "Bear Cub", .cast "Thranduil's Decree", .pick ["Bear Cub"], .wait .upkeep, .cast "Bear Cub"]
    fun r => [onField r "Bear Cub" == 1, r.game.turn == 7],
  p "Ruling: Uneasy Partings asks the owner" { field := ["Bear Cub"], hand := ["Bilbo, Luckwearer", "Uneasy Partings"], theirs := ["Serra Angel"] }
    [.cast "Bilbo, Luckwearer" 1, .pick ["Bear Cub"], .pick ["Serra Angel"], .resolve, .cast "Uneasy Partings", .pick ["Bear Cub"], .pick ["bottom"]] fun r => [onTop r 1 == ["Wastes"], r.count .library "Bear Cub" (some 0) == 1],
  p "Ruling: Wizard's Staff lets each instance choose" { field := ["Wizard's Staff", "Nori, Teller of Tales", "Bear Cub"] }
    [.use "Wizard's Staff", .pick ["Nori, Teller of Tales"], .resolve, .attack ["Nori, Teller of Tales", "Bear Cub"], .pick ["Bear Cub"], .pick ["Nori, Teller of Tales"], .wait .endCombat]
    fun r => [r.has "Bear Cub" .firstStrike, r.has "Nori, Teller of Tales" .firstStrike]]

private def black : List Test := [
  p "Ruling: Azog and a target that got away" { hand := ["Azog, Moria's Ruin"], theirs := ["Serra Angel"], theirHand := ["Unsummon"] } [.cast "Azog, Moria's Ruin", .pick ["Serra Angel"]]
    (fun r => [inHand r "Serra Angel" 1 == 1, onField r "Goblin Army" == 0]) [.once "Azog, Moria's Ruin", .cast "Unsummon", .pick ["Serra Angel"]],
  p "Ruling: Azog and the power a creature had" { field := ["Bear Cub"], hand := ["Azog, Moria's Ruin"] } [.cast "Azog, Moria's Ruin", .pick ["Bear Cub"]] (fun r => [r.pt "Goblin Army" == some (5, 5)]) (fix := withCounters "Bear Cub" .p1p1 3),
  p "Ruling: Gollum, Riddle Master, has no riddle left" { field := ["Gollum, Riddle Master"], hand := [] , theirHand := ["Opt", "Opt", "Opt", "Boltwave"] } [.wait .endStep, .wait .endCombat]
    (fun r => [r.counters "Gollum, Riddle Master" .p1p1 == 0, r.life 0 == 17]) [.wait .main1 true, .cast "Opt", .resolve, .cast "Opt", .resolve, .cast "Opt", .resolve, .cast "Boltwave"],
  p "Ruling: Gollum, Riddle Master, asks three times" { hand := ["Gollum, Riddle Master"], theirHand := ["Opt", "Opt", "Opt", "Boltwave"] } [.cast "Gollum, Riddle Master", .pick ["odd"], .wait .endStep, .wait .endCombat]
    (fun r => [r.counters "Gollum, Riddle Master" .p1p1 == 1, r.life 0 == 19, r.life 1 == 18, r.handSize 0 == 1])
    [.wait .main1 true, .cast "Opt", .resolve, .cast "Opt", .resolve, .cast "Opt", .resolve, .cast "Boltwave"],
  p "Ruling: Gollum the Abandoned loses its target" { hand := ["Gollum the Abandoned"], theirYard := ["Think Twice"] } [.cast "Gollum the Abandoned", .pick ["Think Twice"]]
    (fun r => [r.life 1 == 20, r.handSize 1 == 1]) [.once "Gollum the Abandoned", .cast "Think Twice"],
  p "Ruling: Great Fierce Bee dies with others" { field := ["Great Fierce Bee", "Savannah Lions"], hand := ["Slagstorm"], library := ["Forest", "Opt"] } [.cast "Slagstorm", .pick ["mode 0"], .pick ["Great Fierce Bee", "Savannah Lions"], .pick ["Forest"]]
    fun r => [yard r "Great Fierce Bee" == 1, onTop r 1 == ["Opt"]],
  p "Ruling: Great Fierce Bee dies alone" { field := ["Great Fierce Bee"], hand := ["Stab"], library := ["Forest", "Opt"] } [.cast "Stab", .pick ["Great Fierce Bee"]] fun r => [yard r "Great Fierce Bee" == 1, onTop r 1 == ["Forest"]],
  p "Ruling: Head of the Hunt and a discarded creature" { field := ["Head of the Hunt"], hand := ["Stony-Voiced Goblins"], theirHand := ["Bear Cub"] } [.cast "Stony-Voiced Goblins"] fun r => [yard r "Bear Cub" == 1, onField r "Wolf" == 0],
  p "Ruling: Head of the Hunt dies at the same time" { field := ["Head of the Hunt"], hand := ["Slagstorm"], theirs := ["Lake-town Lookout"], theirLibrary := ["Opt"] } [.cast "Slagstorm", .pick ["mode 0"]]
    fun r => [exiled r "Lake-town Lookout" == 1, onField r "Human Soldier" == 0, yard r "Head of the Hunt" == 1, yours r "Wolf" == 1],
  p "Ruling: Inside Information and an adventure" { hand := ["Inside Information"], theirLibrary := ["Smaug, the Great Calamity"], theirs := ["Serra Angel"] }
    [.cast "Inside Information", .num 1, .pick ["player 1"], .resolve, .cast "Smaug, the Great Calamity" 1, .pick ["Serra Angel"], .resolve, .cast "Smaug, the Great Calamity"]
    fun r => [r.life 0 == 15, yard r "Serra Angel" == 1, yours r "Smaug, the Great Calamity" == 1, tappedLands r == 10],
  p "Ruling: Inside Information and an extra cost" { field := ["Savannah Lions"], hand := ["Inside Information"], theirLibrary := ["Stir Up Trouble"], theirs := ["Serra Angel"] }
    [.cast "Inside Information", .num 1, .pick ["player 1"], .resolve, .cast "Stir Up Trouble", .pick ["mode 0"], .pick ["Serra Angel"]] fun r => [r.life 0 == 19, yard r "Savannah Lions" == 1, yard r "Serra Angel" == 1, tappedLands r == 3],
  p "Ruling: The Master of Lake-town counts its own graveyard" { field := ["The Master of Lake-town"], hand := ["Hero's Downfall"], yard := seven.drop 2 } [.cast "Hero's Downfall", .pick ["The Master of Lake-town"]] fun r => [r.handSize 0 == 1],
  p "Ruling: Nighthowl Pursuer checks once" { field := ["Nighthowl Pursuer", "Serra Angel"], theirHand := ["Hero's Downfall"] } [.attack ["Nighthowl Pursuer"], .wait .endCombat]
    (fun r => [r.life 1 == 17, yard r "Serra Angel" == 1]) [.wait .declareAttackers, .cast "Hero's Downfall", .pick ["Serra Angel"]],
  p "Ruling: Rhovanion Rampager and the power a creature had" { field := ["Rhovanion Rampager", "Bear Cub"] } [.attack ["Rhovanion Rampager"], .yes, .wait .endCombat] (fun r => [r.pt "Rhovanion Rampager" == some (7, 6)])
    (fix := withCounters "Bear Cub" .p1p1 2),
  p "Ruling: Supper for Spiders lasts" { hand := ["Hero's Downfall", "Supper for Spiders"], theirs := ["Bard the Bowman"] } ([.cast "Hero's Downfall", .pick ["Bard the Bowman"], .resolve, .cast "Supper for Spiders", .resolve] ++ nextMain)
    fun r => [isType r "Bard the Bowman" .artifact, !isType r "Bard the Bowman" .creature, legendary r "Bard the Bowman"],
  p "Ruling: Supper for Spiders leaves abilities" { hand := ["Stab", "Supper for Spiders", "Quick Study"], theirs := ["Lakeshore Apothecary"] }
    [.cast "Stab", .pick ["Lakeshore Apothecary"], .resolve, .cast "Supper for Spiders", .resolve, .cast "Quick Study"] fun r => [r.counters "Lakeshore Apothecary" .p1p1 == 1, !isType r "Lakeshore Apothecary" .creature]]

private def red : List Test := [
  p "Ruling: Balin discards an empty hand" { field := tale, hand := ["Balin, Loremaster"] } [.cast "Balin, Loremaster", .yes] fun r => [r.handSize 0 == 0, r.life 1 == 20, hasStory r],
  -- 12 only after Eagle's own ability has resolved
  p "Ruling: Desert Were-Worm and later power" { field := ["Desert Were-Worm", "Eagle of the Great Shelf", "Bear Cub", "Bear Cub", "Bear Cub"] } [.attack ["Desert Were-Worm", "Eagle of the Great Shelf"], .wait .main2]
    fun r => [r.life 1 == 8, r.tapped "Desert Were-Worm"],
  p "Ruling: Gandalf, Spark Starter, keeps the division" { hand := ["Gandalf, Spark Starter"], theirs := ["Bear Cub"], theirHand := ["Unsummon"] } [.cast "Gandalf, Spark Starter", .pick ["Bear Cub", "player 1"], .num 2]
    (fun r => [r.life 1 == 19, inHand r "Bear Cub" 1 == 1]) [.once "Gandalf, Spark Starter", .cast "Unsummon", .pick ["Bear Cub"]],
  p "Ruling: Last Light of Durin's Day finds a changeling" { field := ["Last Light of Durin's Day"], hand := ["Mountain"], library := ["Bear Cub", "Taurean Mauler"] } [.play "Mountain", .pick ["library"], .pick ["Bear Cub", "Taurean Mauler"]]
    (fun r => [onField r "Taurean Mauler" == 1]) (fix := withCounters "Last Light of Durin's Day" (.named "quest") 5),
  p "Ruling: Snowslope Hunter and a land" { field := ["Snowslope Hunter", "Bear Cub"], hand := ["Island"], library := ["Forest"] } [.use "Snowslope Hunter", .pick ["Bear Cub"], .resolve, .play "Forest", .play "Island"]
    fun r => [landCount r == 17, r.game.turn == 7],
  p "Ruling: Bolg and damage that was there before" { field := ["Serra Angel"], hand := ["Pinecone Strike", "Bolg of the North"], theirs := ["Ordinary Bear"] }
    [.cast "Pinecone Strike", .pick ["mode 0"], .pick ["Ordinary Bear"], .resolve, .cast "Bolg of the North", .yes, .pick ["Ordinary Bear"]] fun r => [exiled r "Ordinary Bear" == 1, r.pt "Goblin Army" == some (2, 2)]]

private def green : List Test := [
  p "Ruling: Beorn the Fierce leaves" { field := ["Beorn the Fierce", "Bear Cub", "Savannah Lions"], hand := ["Unsummon"] }
    [.wait .beginCombat, .pick ["Savannah Lions"], .resolve, .cast "Unsummon", .pick ["Beorn the Fierce"], .wait .endStep, .wait .upkeep]
    fun r => [r.pt "Savannah Lions" == some (2, 1), hasType r "Savannah Lions" .bear, r.has "Savannah Lions" .trample],
  p "Ruling: Beorn's Hospitality stays a creature" { field := ["Beorn's Hospitality"] } ([.use "Beorn's Hospitality", .resolve] ++ nextMain ++ [.attack ["Beorn's Hospitality"], .wait .endCombat]) fun r => [r.life 1 == 5],
  p "Ruling: Cantankerous Keepers still cost green mana" { field := only ["Llanowar Elves"] 6, hand := ["Cantankerous Keepers"] } [.cast "Cantankerous Keepers"] fun r => [tappedLands r == 1],
  p "Ruling: Dancing from Dark to Dawn and X" { field := ["Dancing from Dark to Dawn", "Savannah Lions"], hand := ["Wildwood Scourge"] } [.cast "Wildwood Scourge", .num 3, .pick ["Savannah Lions"]]
    fun r => [r.pt "Savannah Lions" == some (6, 5), r.pt "Wildwood Scourge" == some (3, 3)],
  p "Ruling: Galion shares the size it has now" { field := ["Galion, Elvenking's Butler", "Savannah Lions"] } [.attack ["Galion, Elvenking's Butler"], .pick ["Savannah Lions"], .wait .endCombat] (fun r => [r.pt "Savannah Lions" == some (7, 7)])
    (fix := withCounters "Galion, Elvenking's Butler" .p1p1 2 ∘ withCounters "Savannah Lions" .p1p1 1),
  p "Ruling: Mirkwood Pathmaker in a graveyard" { yard := ["Mirkwood Pathmaker"] } [.resolve] fun r => [powerIn r .graveyard "Mirkwood Pathmaker" == some 15],
  p "Ruling: Nasty Little Rabbit checks twice" { field := ["Nasty Little Rabbit", "Serra Angel"], theirHand := ["Hero's Downfall"] } [.wait .endCombat] (fun r => [r.pt "Nasty Little Rabbit" == some (1, 2)])
    [.wait .beginCombat, .cast "Hero's Downfall", .pick ["Serra Angel"]],
  p "Ruling: Old Fat Spider draws before the spell resolves" { field := ["Old Fat Spider"], hand := ["Cancel"], theirHand := ["Hero's Downfall"] } [.cast "Cancel", .pick ["Hero's Downfall"]]
    (fun r => [onField r "Old Fat Spider" == 1, r.handSize 0 == 1]) [.cast "Hero's Downfall", .pick ["Old Fat Spider"]],
  p "Ruling: Part in Friendship and a card with X" { field := ["Part in Friendship", "Savannah Lions", "Swamp"], hand := ["Stab"], library := ["Wildwood Scourge", "Boltwave"], noLands := true } [.cast "Stab", .pick ["Savannah Lions"]]
    fun r => [yard r "Wildwood Scourge" == 1, r.handSize 0 == 0, onTop r 1 == ["Boltwave"]],
  p "Ruling: Radagast was the first creature spell" { hand := ["Radagast of Rhosgobel", "Ordinary Bear"] } [.cast "Radagast of Rhosgobel", .resolve, .cast "Ordinary Bear"] fun r => [tappedLands r == 8],
  p "Ruling: Radagast and X" { field := ["Radagast of Rhosgobel"], hand := ["Wildwood Scourge"] } [.cast "Wildwood Scourge", .num 2] fun r => [tappedLands r == 1, r.pt "Wildwood Scourge" == some (2, 2)],
  p "Ruling: Radagast and a sorcery first" { field := ["Radagast of Rhosgobel"], hand := ["Boltwave", "Ordinary Bear"] } [.cast "Boltwave", .resolve, .cast "Ordinary Bear"] fun r => [tappedLands r == 3],
  p "Ruling: Wood Elves may fail to find" { hand := ["Wood Elves"], library := ["Forest"] } [.cast "Wood Elves", .pick []] fun r => [landCount r == 15, onField r "Wood Elves" == 1],
  -- landfall
  p "Ruling: landfall and a permanent that becomes a land" { field := ["Attercop", "Bear Cub"], hand := ["Imprisoned in the Moon"] } [.cast "Imprisoned in the Moon", .pick ["Bear Cub"]] fun r => [r.pt "Attercop" == some (2, 1), landCount r == 16],
  p "Ruling: landfall and a land that isn't played" { field := ["Attercop"], hand := ["Wood Elves"], library := ["Forest"] } [.cast "Wood Elves", .pick ["Forest"]] fun r => [r.pt "Attercop" == some (3, 2)],
  -- amassing
  p "Ruling: an Army enters without counters" { field := ["Mentor of the Meek", "Fearsome Goblin Pair"], hand := ["Stab"] } [.cast "Stab", .pick ["Fearsome Goblin Pair"], .yes] fun r => [r.handSize 0 == 1, r.pt "Goblin Army" == some (4, 4)],
  p "Ruling: a changeling is an Army" { field := ["Three Tree Mascot"], hand := ["Tidings of War"] } [.cast "Tidings of War"] fun r => [r.pt "Three Tree Mascot" == some (3, 2), onField r "Goblin Army" == 0]]

private def gold : List Test := [
  p "Ruling: Bard, King of Dale, and two Armies" { field := ["Bard, King of Dale"], hand := ["Rage into the Valley"] } [.cast "Rage into the Valley"] fun r => [onField r "Goblin Army" == 1, r.pt "Goblin Army" == some (2, 2), r.handSize 0 == 2],
  p "Ruling: Bard, King of Dale, and copies" { field := ["Bard, King of Dale"], hand := ["The Notary Hobbits"] } [.cast "The Notary Hobbits"] fun r => [onField r "The Notary Hobbits" == 5],
  p "Ruling: Bard the Bowman and a recruit" { field := ["Bard the Bowman"], hand := ["Opt", "Patient Instructor"], library := ["Forest", "Opt"] }
    [.cast "Opt", .resolve, .cast "Patient Instructor", .pick ["Opt"], .pick ["Human Soldier"]] fun r => [r.pt "Human Soldier" == some (2, 2), r.has "Human Soldier" .lifelink],
  p "Ruling: Bard's Company needs its Human only at first" { field := ["Lake-town Lookout"], hand := ["Bard's Company"], theirHand := ["Stab"] } [.wait .beginCombat, .cast "Bard's Company", .wait .endCombat]
    (fun r => [onField r "Bard's Company" == 1, yard r "Lake-town Lookout" == 1]) [.wait .beginCombat, .cast "Stab", .pick ["Lake-town Lookout"]],
  -- BUG Ruling: Bifur completes a story
  -- p "Ruling: Bifur completes a story" { field := "Bear Cub" :: tale, hand := ["Bifur, Melodic Rider"] } [.cast "Bifur, Melodic Rider", .pick ["Bear Cub"], .pick ["Bifur, Melodic Rider"]]
  --   fun r => [r.pt "Bear Cub" == some (3, 3), r.pt "Bifur, Melodic Rider" == some (5, 6)],
  p "Ruling: Chief Warg's Company keeps attacking" { field := ["Chief Warg's Company", "Wargling", "Bejeweled Warg"], hand := ["Stab"] }
    [.attack ["Chief Warg's Company"], .wait .declareAttackers, .cast "Stab", .pick ["Wargling"], .wait .endCombat] fun r => [r.life 1 == 15, yard r "Wargling" == 1],
  p "Ruling: hone counters stay with the Equipment" { field := ["Sting, Bilbo's Sword", "Bear Cub", "Savannah Lions"] } [.use "Sting, Bilbo's Sword", .pick ["Bear Cub"], .resolve, .use "Sting, Bilbo's Sword", .pick ["Savannah Lions"]]
    (fun r => [r.pt "Bear Cub" == some (2, 2), r.pt "Savannah Lions" == some (4, 1)]) (fix := withCounters "Sting, Bilbo's Sword" .hone 2),
  p "Ruling: Eagle's Rescue loses its target" { field := ["Llanowar Elves"], yard := ["Eagle's Rescue"], theirHand := ["Stab"] } [.use "Eagle's Rescue", .pick ["Llanowar Elves"]]
    (fun r => [yard r "Eagle's Rescue" == 1, yard r "Llanowar Elves" == 1]) [.cast "Stab", .pick ["Llanowar Elves"]],
  p "Ruling: The Great Goblin looks at each creature" { field := ["The Great Goblin", "Swab Goblin", "Bear Cub"], yard := ["Moment of Glory"] } [.cast "Moment of Glory", .pick ["Swab Goblin"]] fun r => [r.life 1 == 16, r.pt "The Great Goblin" == some (4, 3)],
  p "Ruling: Thranduil, the Elvenking, and a mana ability" { field := ["Thranduil, the Elvenking"], yard := ["Llanowar Elves"], noLands := true } [.special "use Thranduil, the Elvenking"] fun r => [floating r == 1, r.tapped "Thranduil, the Elvenking"],
  p "Ruling: Thranduil, the Elvenking, and another graveyard" { field := ["Thranduil, the Elvenking"], theirYard := ["Guardian of the Halls"] } [.use "Thranduil, the Elvenking"]
    (fun r => [r.pt "Thranduil, the Elvenking" == some (5, 6)]) |> impossible,
  p "Ruling: Thranduil's Company and more lands" { field := ["Thranduil's Company", "Llanowar Elves"], hand := ["Forest", "Island", "Swamp", "Beorn, Reluctant Host"] }
    [.cast "Beorn, Reluctant Host" 1, .resolve, .play "Forest", .resolve, .play "Island", .resolve, .play "Swamp"] fun r => [landCount r == 18, r.game.turn == 5],
  p "Ruling: Tom, Bert, and William, and the power a creature had" { field := ["Tom, Bert, and William", "Bear Cub"] } [.use "Tom, Bert, and William", .pick ["Bear Cub"]] (fun r => [r.handSize 0 == 3]) (fix := withCounters "Bear Cub" .p1p1 2),
  p "Ruling: Glamdring doesn't replace colored mana" { field := ["Glamdring, Foe-hammer", "Serra Angel"], hand := ["Quick Study"] } [.use "Glamdring, Foe-hammer", .pick ["Serra Angel"], .resolve, .cast "Quick Study"] fun r => [tappedLands r == 3],
  p "Ruling: Glamdring and an adventure" { field := ["Glamdring, Foe-hammer", "Bear Cub"], hand := ["Smaug, the Great Calamity"], theirs := ["Serra Angel"] }
    [.use "Glamdring, Foe-hammer", .pick ["Bear Cub"], .resolve, .cast "Smaug, the Great Calamity" 1, .pick ["Serra Angel"], .resolve] fun r => [tappedLands r == 5, yard r "Serra Angel" == 1]]

private def adventures : List Test := [
  p "Ruling: a countered adventure" { hand := ["Bilbo Baggins, Burglar"], theirHand := ["Cancel"] } [.cast "Bilbo Baggins, Burglar" 1] (fun r => [yard r "Bilbo Baggins, Burglar" == 1, !away r "Take a Glance"]) [.cast "Cancel", .pick ["Take a Glance"]],
  -- BUG Ruling: an adventure without its target
  -- p "Ruling: an adventure without its target" { hand := ["Smaug, the Great Calamity"], theirs := ["Bear Cub"], theirHand := ["Unsummon"] } [.cast "Smaug, the Great Calamity" 1, .pick ["Bear Cub"]]
  --   (fun r => [yard r "Smaug, the Great Calamity" == 1, !away r "Spew Flame"]) [.cast "Unsummon", .pick ["Bear Cub"]],
  p "Ruling: exiled, but not by an adventure" { hand := ["Angel of Finality"], yard := ["Bilbo Baggins, Burglar"] } [.cast "Angel of Finality", .pick ["player 0"], .resolve, .cast "Bilbo Baggins, Burglar"]
    (fun r => [exiled r "Bilbo Baggins, Burglar" == 1]) |> impossible,
  p "Ruling: an adventurer card is no sorcery card" { hand := ["Most Decrepit Old Bird"], library := ["Bilbo Baggins, Burglar", "Forest", "Forest", "Opt"] }
    [.cast "Most Decrepit Old Bird" 1, .pick ["Bilbo Baggins, Burglar", "Forest", "Forest", "Opt"], .resolve] fun r => [inHand r "Opt" == 1, yard r "Bilbo Baggins, Burglar" == 1],
  p "Ruling: a creature from an adventure keeps to its timing" { hand := ["Bilbo Baggins, Burglar"] } [.cast "Bilbo Baggins, Burglar" 1, .wait .upkeep, .cast "Bilbo Baggins, Burglar"] fun r => [onField r "Bilbo Baggins, Burglar" == 1, r.game.turn == 7]]

def rulings : List Test := white ++ blue ++ black ++ red ++ green ++ gold ++ adventures

end MTG.Test.HOB
