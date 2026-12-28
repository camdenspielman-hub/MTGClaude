import MTG.Test.TMT.Red

/-! # Scenarios for Teenage Mutant Ninja Turtles: green cards -/

namespace MTG.Test.TMT
open MTG.Cards

/-- Is one creature the most that can block this one? -/
def oneBlocker (r : Result) (n : String) : Bool := (r.named .battlefield n).any fun o => (r.game.env.chars o).quality (.cantBeBlockedByMoreThan 1)

private def green1 : List Test := [
  p "Courier of Comestibles" { hand := ["Courier of Comestibles"], library := ["Opt", "Anchovy & Banana Pizza"] }
    [.cast "Courier of Comestibles", .yes, .pick ["Anchovy & Banana Pizza"]]
    fun r => [inHand r "Anchovy & Banana Pizza" == 1, onField r "Food" == 0],
  p "Courier of Comestibles finds nothing" { hand := ["Courier of Comestibles"], library := ["Opt"] } [.cast "Courier of Comestibles", .yes]
    fun r => [r.handSize 0 == 0, onField r "Food" == 1],
  p "Courier of Comestibles doesn't search" { hand := ["Courier of Comestibles"], library := ["Anchovy & Banana Pizza"] } [.cast "Courier of Comestibles", .no]
    fun r => [r.handSize 0 == 0, onField r "Food" == 1],
  p "Cowabunga!" { hand := ["Cowabunga!"], library := ["Opt", "Forest", "Bebop, Warthog Warrior", "Stab", "Unsummon"] }
    [.cast "Cowabunga!", .pick ["Bebop, Warthog Warrior"]]
    fun r => [inHand r "Bebop, Warthog Warrior" == 1, r.handSize 0 == 1, onTop r 1 == ["Unsummon"]],
  p "Cowabunga! for a land" { hand := ["Cowabunga!"], library := ["Bear Cub", "Forest", "Stab", "Stab", "Unsummon"] } [.cast "Cowabunga!", .pick ["Forest"]]
    fun r => [inHand r "Forest" == 1, inLibrary r "Bear Cub" == 1],
  p "Cowabunga! and other creatures" { hand := ["Cowabunga!"], library := ["Bear Cub", "Stab", "Stab", "Stab", "Unsummon"] } [.cast "Cowabunga!"]
    fun r => [r.handSize 0 == 0, onTop r 1 == ["Unsummon"]],
  p "Frog Butler" { field := ["Frog Butler"], theirs := ["Serra Angel"] } [.use "Frog Butler"]
    fun r => [r.has "Frog Butler" .reach, r.has "Frog Butler" .deathtouch, tappedLands r == 2],
  p "Frog Butler makes mana" { field := ["Frog Butler"], hand := ["Savannah Lions"], noLands := true } [.cast "Savannah Lions"]
    fun r => [onField r "Savannah Lions" == 1, r.tapped "Frog Butler"],
  p "Groundchuck & Dirtbag" { field := ["Groundchuck & Dirtbag"], hand := ["Bear Cub"] } [.cast "Bear Cub"]
    fun r => [onField r "Bear Cub" == 1, tappedLands r == 1, r.has "Groundchuck & Dirtbag" .trample],
  p "Groundchuck & Dirtbag, not for others" { theirs := ["Groundchuck & Dirtbag"], hand := ["Bear Cub"] } [.cast "Bear Cub"] fun r => [tappedLands r == 2],
  p "Guac & Marshmallow Pizza" { field := ["Bear Cub"], hand := ["Guac & Marshmallow Pizza"] }
    [.cast "Guac & Marshmallow Pizza", .pick ["Bear Cub"], .resolve, .use "Guac & Marshmallow Pizza"]
    (fun r => [r.pt "Bear Cub" == some (4, 4), !r.tapped "Bear Cub", r.life 0 == 23]) (fix := tappedAtFirst "Bear Cub"),
  p "Leatherhead, Swamp Stalker" { hand := ["Leatherhead, Swamp Stalker"], theirs := ["Goldvein Pick", "Bear Cub"] }
    ([.cast "Leatherhead, Swamp Stalker"] ++ nextMain ++ [.attack ["Leatherhead, Swamp Stalker"], .yes, .pick ["Goldvein Pick"], .wait .main2])
    fun r => [r.life 1 == 15, yard r "Goldvein Pick" == 1, !r.has "Leatherhead, Swamp Stalker" .hexproof, r.counters "Leatherhead, Swamp Stalker" (.keyword .hexproof) == 0],
  p "Leatherhead keeps the counter" { hand := ["Leatherhead, Swamp Stalker"], theirs := ["Goldvein Pick"] }
    ([.cast "Leatherhead, Swamp Stalker"] ++ nextMain ++ [.attack ["Leatherhead, Swamp Stalker"], .no, .wait .main2])
    fun r => [r.life 1 == 15, onField r "Goldvein Pick" == 1, r.has "Leatherhead, Swamp Stalker" .hexproof],
  p "Michelangelo, Game Master" { field := ["Michelangelo, Game Master", "Bear Cub"], hand := ["Unsummon"] } (gone ++ [.wait .endStep])
    fun r => [r.pt "Michelangelo, Game Master" == some (4, 4)],
  p "Michelangelo, Game Master, nobody has left" { field := ["Michelangelo, Game Master"], hand := ["Unsummon"], theirs := ["Bear Cub"] } (gone ++ [.wait .endStep])
    fun r => [r.pt "Michelangelo, Game Master" == some (3, 3)],
  p "Michelangelo, Improviser" { field := ["Michelangelo, Improviser"], hand := ["Serra Angel", "Bear Cub", "Forest", "Island"] }
    [.attack ["Michelangelo, Improviser"], .pick ["Serra Angel"], .pick ["Forest"], .wait .main2]
    fun r => [r.life 1 == 16, onField r "Serra Angel" == 1, landCount r == 16, inHand r "Bear Cub" == 1, inHand r "Island" == 1],
  p "Michelangelo, Improviser, sneaking" { field := ["Bear Cub"], hand := ["Michelangelo, Improviser"] }
    (sneakIn "Michelangelo, Improviser" ++ [.pick ["Bear Cub"], .pick ["Bear Cub"], .wait .main2])
    fun r => [r.life 1 == 16, onField r "Bear Cub" == 1, r.handSize 0 == 0, tappedLands r == 4],
  p "Michelangelo, Mutant BFF" { field := ["Michelangelo, Mutant BFF", "Bear Cub", "Savannah Lions"], theirs := ["Serra Angel"] }
    [.attack ["Michelangelo, Mutant BFF"], .wait .main2]
    (fun r => [onField r "Mutagen" == 1, oneBlocker r "Bear Cub", !oneBlocker r "Savannah Lions", !oneBlocker r "Serra Angel"])
    (fix := withCounters "Bear Cub" (.named "charge") 1),
  p "Michelangelo, Mutant BFF, enters" { hand := ["Michelangelo, Mutant BFF"] } [.cast "Michelangelo, Mutant BFF"] fun r => [controls r "Mutagen" == 1],
  p "Michelangelo, Weirdness to 11" { field := ["Bear Cub"], hand := ["Michelangelo, Weirdness to 11"] }
    [.cast "Michelangelo, Weirdness to 11", .resolve, .use "Mutagen", .pick ["Bear Cub"]] fun r => [r.pt "Bear Cub" == some (4, 4)],
  p "Michelangelo, Weirdness to 11, and somebody else's creature" { theirs := ["Bear Cub"], hand := ["Michelangelo, Weirdness to 11"] }
    [.cast "Michelangelo, Weirdness to 11", .resolve, .use "Mutagen", .pick ["Bear Cub"]] fun r => [r.pt "Bear Cub" == some (3, 3)],
  p "Michelangelo's Technique" { hand := ["Michelangelo's Technique"], library := ["Bear Cub", "Serra Angel", "Savannah Lions", "Opt", "Opt", "Opt", "Opt", "Opt", "Stab"] } [.cast "Michelangelo's Technique", .pick ["Serra Angel"], .pick ["Savannah Lions"]]
    fun r => [onField r "Serra Angel" == 1, onField r "Savannah Lions" == 1, inLibrary r "Bear Cub" == 1, onTop r 1 == ["Stab"], tappedLands r == 5],
  -- with the Angel chosen first, 1 is all that's left
  p "Michelangelo's Technique, 6 altogether" { hand := ["Michelangelo's Technique"], library := ["Bear Cub", "Serra Angel"] }
    [.cast "Michelangelo's Technique", .pick ["Serra Angel"]] fun r => [onField r "Serra Angel" == 1, inLibrary r "Bear Cub" == 1],
  p "Michelangelo's Technique, sneaking" { field := ["Savannah Lions"], hand := ["Michelangelo's Technique"], library := ["Bear Cub"] }
    (sneakIn "Michelangelo's Technique" "Savannah Lions" ++ [.pick ["Bear Cub"]]) fun r => [onField r "Bear Cub" == 1, !r.tapped "Bear Cub", tappedLands r == 4],
  p "Mona Lisa, Science Geek" { field := ["Mona Lisa, Science Geek"], hand := ["Bear Cub"], noLands := true } [.cast "Bear Cub"]
    (fun r => [onField r "Bear Cub" == 1, r.tapped "Mona Lisa, Science Geek", r.has "Mona Lisa, Science Geek" .reach])
    (fix := withCounters "Mona Lisa, Science Geek" .p1p1 1),
  p "Mona Lisa's power" { field := ["Mona Lisa, Science Geek"], hand := ["Bear Cub"], noLands := true } [.cast "Bear Cub"] fun r => [inHand r "Bear Cub" == 1],
  p "Mutagen Man, Living Ooze" { hand := ["Mutagen Man, Living Ooze"] }
    [.cast "Mutagen Man, Living Ooze", .num 2, .resolve, .use "Mutagen", .pick ["Mutagen Man, Living Ooze"], .resolve, .use "Mutagen", .pick ["Mutagen Man, Living Ooze"]]
    fun r => [r.pt "Mutagen Man, Living Ooze" == some (4, 5), onField r "Mutagen" == 0, tappedLands r == 4, r.has "Mutagen Man, Living Ooze" .trample],
  p "Mutagen Man and artifacts that aren't tokens" { field := ["Mutagen Man, Living Ooze", "Fishing Pole", "Improvised Arsenal"] } [.use "Improvised Arsenal"]
    fun r => [tappedLands r == 5, onField r "Improvised Arsenal" == 2] ]

private def green2 : List Test := [
  p "Mutant Chain Reaction" { hand := ["Mutant Chain Reaction"], theirs := ["Serra Angel"] } [.cast "Mutant Chain Reaction", .pick ["Serra Angel"]]
    fun r => [yard r "Serra Angel" == 1, controls r "Mutagen" == 1],
  p "Mutant Chain Reaction on an enchantment" { hand := ["Mutant Chain Reaction"], theirs := ["Phyrexian Arena", "Goldvein Pick"] }
    [.cast "Mutant Chain Reaction", .pick ["Phyrexian Arena"]] fun r => [yard r "Phyrexian Arena" == 1, onField r "Goldvein Pick" == 1],
  p "Mutant Chain Reaction without a target" { hand := ["Mutant Chain Reaction"], theirs := ["Bear Cub"] } [.cast "Mutant Chain Reaction"]
    fun r => [onField r "Bear Cub" == 1, controls r "Mutagen" == 1],
  p "New Generation's Technique" { hand := ["New Generation's Technique"], library := ["Opt", "Forest", "Island", "Forest"] }
    [.cast "New Generation's Technique", .pick ["Forest", "Island"]] fun r => [landCount r == 17, tappedLands r == 6, inLibrary r "Forest" == 1],
  p "New Generation's Technique, sneaking" { field := ["Bear Cub"], hand := ["New Generation's Technique"], library := ["Opt", "Forest"] }
    (sneakIn "New Generation's Technique" ++ [.pick ["Forest"]]) fun r => [landCount r == 16, tappedLands r == 4],
  p "Novel Nunchaku" { field := ["Bear Cub"], hand := ["Novel Nunchaku"], theirs := ["Savannah Lions"] }
    [.cast "Novel Nunchaku", .pick ["Bear Cub"], .pick ["Savannah Lions"]]
    fun r => [r.pt "Bear Cub" == some (3, 3), r.has "Bear Cub" .trample, damageOn r "Bear Cub" == [2], yard r "Savannah Lions" == 1],
  p "Novel Nunchaku without a fight" { field := ["Bear Cub"], hand := ["Novel Nunchaku"], theirs := ["Savannah Lions"] }
    [.cast "Novel Nunchaku", .pick ["Bear Cub"], .pick []] fun r => [r.pt "Bear Cub" == some (3, 3), onField r "Savannah Lions" == 1],
  p "Novel Nunchaku moves" { field := ["Bear Cub", "Novel Nunchaku"], theirs := ["Savannah Lions"] } [.use "Novel Nunchaku", .pick ["Bear Cub"]]
    fun r => [r.pt "Bear Cub" == some (3, 3), onField r "Savannah Lions" == 1, tappedLands r == 3],
  p "Party Dude" { hand := ["Party Dude"] } [.cast "Party Dude"] fun r => [controls r "Food" == 1, controls r "Food" 1 == 1],
  p "Party Dude, level 2" { field := ["Party Dude", "Goldvein Pick"], hand := ["Disenchant", "Disenchant"], theirs := ["Fishing Pole"] }
    [.use "Party Dude", .resolve, .cast "Disenchant", .pick ["Fishing Pole"], .resolve, .cast "Disenchant", .pick ["Goldvein Pick"]]
    fun r => [r.handSize 0 == 1, yard r "Goldvein Pick" == 1],
  p "Party Dude, level 3" { field := ["Party Dude", "Bear Cub"], hand := ["Opt", "Opt", "Stab"] }
    [.use "Party Dude", .resolve, .use "Party Dude", .resolve, .attack ["Bear Cub"], .pick ["Bear Cub"], .wait .endCombat]
    fun r => [r.life 1 == 15, r.pt "Bear Cub" == some (5, 5)],
  p "Party Dude, attacked" { field := ["Party Dude"], hand := ["Opt", "Opt", "Stab"], theirs := ["Bear Cub"] } [.use "Party Dude", .resolve, .use "Party Dude"]
    (fun r => [r.game.turn == 6, r.life 0 == 18]) [.attack ["Bear Cub"], .wait .endCombat],
  p "Primordial Pachyderm" { hand := ["Primordial Pachyderm"] } [.cast "Primordial Pachyderm"]
    fun r => [r.life 0 == 22, r.has "Primordial Pachyderm" .reach, r.has "Primordial Pachyderm" .trample],
  p "Ragamuffin Raptor" { hand := ["Ragamuffin Raptor"], yard := ["Bear Cub", "Opt", "Everything Pizza"] } [.cast "Ragamuffin Raptor", .pick ["Everything Pizza"]]
    fun r => [inHand r "Everything Pizza" == 1, yard r "Bear Cub" == 1],
  p "Ragamuffin Raptor and a creature" { hand := ["Ragamuffin Raptor"], yard := ["Bear Cub", "Opt"] } [.cast "Ragamuffin Raptor", .pick ["Bear Cub"]]
    fun r => [inHand r "Bear Cub" == 1],
  p "Ragamuffin Raptor returns nothing" { hand := ["Ragamuffin Raptor"], yard := ["Opt", "Goldvein Pick"] } [.cast "Ragamuffin Raptor"]
    fun r => [r.handSize 0 == 0, onField r "Ragamuffin Raptor" == 1],
  -- two blockers for one attacker aren't a legal declaration, so nobody blocks
  p "Rocksteady, Crash Courser" { field := ["Rocksteady, Crash Courser", "Zoo Escapees", "Bear Cub"], theirs := ["Gleaming Barrier", "Gleaming Barrier"] }
    [.attack ["Rocksteady, Crash Courser"], .wait .endCombat]
    (fun r => [r.life 1 == 13, oneBlocker r "Zoo Escapees", !oneBlocker r "Bear Cub"])
    [.block [("Gleaming Barrier", "Rocksteady, Crash Courser"), ("Gleaming Barrier", "Rocksteady, Crash Courser")]],
  p "Rocksteady, one blocker" { field := ["Rocksteady, Crash Courser"], theirs := ["Gleaming Barrier"] } [.attack ["Rocksteady, Crash Courser"], .wait .endCombat]
    (fun r => [r.life 1 == 20, yard r "Gleaming Barrier" == 1]) [.block [("Gleaming Barrier", "Rocksteady, Crash Courser")]],
  p "Rocksteady, forestcycling" { hand := ["Rocksteady, Crash Courser"], library := ["Opt", "Forest"] } [.use "Rocksteady, Crash Courser", .pick ["Forest"]]
    fun r => [inHand r "Forest" == 1],
  p "Saved by the Shell" { field := ["Michelangelo, Game Master"], hand := ["Saved by the Shell"] } [.cast "Saved by the Shell", .pick ["Michelangelo, Game Master"]]
    fun r => [tappedLands r == 1, r.pt "Michelangelo, Game Master" == some (4, 4), r.has "Michelangelo, Game Master" .trample, r.has "Michelangelo, Game Master" .hexproof, r.has "Michelangelo, Game Master" .indestructible],
  p "Saved by the Shell without a Turtle" { field := ["Bear Cub"], hand := ["Saved by the Shell"], theirs := ["Michelangelo, Game Master"] }
    [.cast "Saved by the Shell", .pick ["Bear Cub"]] fun r => [tappedLands r == 2, r.pt "Bear Cub" == some (3, 3)],
  p "Tenderize" { field := ["Bear Cub"], hand := ["Tenderize"], theirs := ["Savannah Lions"] } [.cast "Tenderize", .pick ["Bear Cub"], .pick ["Savannah Lions"]]
    fun r => [yard r "Savannah Lions" == 1, damageOn r "Bear Cub" == [0]],
  p "Transdimensional Bovine" { field := ["Transdimensional Bovine"], hand := ["Bear Cub"], noLands := true } [.cast "Bear Cub"]
    fun r => [onField r "Bear Cub" == 1, r.tapped "Transdimensional Bovine", r.has "Transdimensional Bovine" .flying],
  p "Turtle Power!" { field := ["Michelangelo, Game Master", "Bear Cub"], hand := ["Turtle Power!"], theirs := ["Raphael, Tough Turtle"] } [.cast "Turtle Power!"]
    fun r => [r.pt "Michelangelo, Game Master" == some (5, 5), r.pt "Bear Cub" == some (2, 2), r.pt "Raphael, Tough Turtle" == some (1, 3)],
  p "Venus, Torn Between Worlds" { field := ["Venus, Torn Between Worlds"], hand := ["Burst Lightning"] }
    [.cast "Burst Lightning", .no, .pick ["Venus, Torn Between Worlds"]] fun r => [r.pt "Venus, Torn Between Worlds" == some (7, 7)],
  p "Venus and a creature with a counter" { field := ["Venus, Torn Between Worlds", "Bear Cub", "Savannah Lions"] }
    [.attack ["Bear Cub", "Savannah Lions"], .yes, .wait .main2] (fun r => [r.life 1 == 16, r.handSize 0 == 1, tappedLands r == 1])
    (fix := withCounters "Bear Cub" (.named "charge") 1),
  p "Venus doesn't pay" { field := ["Venus, Torn Between Worlds", "Bear Cub"] } [.attack ["Bear Cub"], .no, .wait .main2]
    (fun r => [r.handSize 0 == 0, tappedLands r == 0]) (fix := withCounters "Bear Cub" (.named "charge") 1),
  p "Venus and creatures without counters" { field := ["Venus, Torn Between Worlds", "Bear Cub"] } [.attack ["Bear Cub", "Venus, Torn Between Worlds"], .wait .main2]
    fun r => [r.life 1 == 13, r.handSize 0 == 0, r.asked.isEmpty],
  p "West Wind Avatar" { hand := ["West Wind Avatar"] } [.cast "West Wind Avatar", .yes, .pick ["Plains"], .wait .endStep]
    fun r => [r.life 0 == 23, landCount r == 14, r.handSize 0 == 1],
  p "West Wind Avatar sacrifices nothing" { hand := ["West Wind Avatar"] } [.cast "West Wind Avatar", .no, .wait .endStep]
    fun r => [r.life 0 == 20, landCount r == 15, r.handSize 0 == 0],
  p "West Wind Avatar attacks" { field := ["West Wind Avatar", "Crustacean Commando"], hand := ["Crustacean Commando"] }
    [.cast "Crustacean Commando", .resolve, .attack ["West Wind Avatar"], .yes, .pick ["Mutagen"], .wait .main2]
    fun r => [r.life 0 == 23, r.life 1 == 13, onField r "Mutagen" == 0, landCount r == 15],
  p "Zoo Escapees" { field := ["Zoo Escapees"], hand := ["Unsummon"] } [.cast "Unsummon", .pick ["Zoo Escapees"]]
    fun r => [controls r "Mutagen" == 1, inHand r "Zoo Escapees" == 1] ]

private def greenRulings : List Test := [
  -- the additional mana is there while the spell is being paid for
  p "Ruling: Groundchuck's mana doesn't wait" { field := ["Groundchuck & Dirtbag", "Forest"], hand := ["Bear Cub"], noLands := true } [.cast "Bear Cub"]
    fun r => [onField r "Bear Cub" == 1, r.tapped "Forest"],
  p "Ruling: Leatherhead has left before the target is chosen" { field := ["Leatherhead, Swamp Stalker"], theirs := ["Goldvein Pick"], theirHand := ["Hero's Downfall"] }
    [.attack ["Leatherhead, Swamp Stalker"], .yes, .pick ["Goldvein Pick"], .wait .main2]
    (fun r => [r.life 1 == 15, onField r "Goldvein Pick" == 1, yard r "Leatherhead, Swamp Stalker" == 1])
    [.wait .combatDamage, .cast "Hero's Downfall", .pick ["Leatherhead, Swamp Stalker"]] |> cannot,
  p "Ruling: Michelangelo's land isn't played" { field := ["Michelangelo, Improviser"], hand := ["Forest", "Island"] }
    [.play "Forest", .attack ["Michelangelo, Improviser"], .pick ["Island"], .wait .main2] fun r => [landCount r == 17],
  p "Ruling: a counter on a creature that is blocked" { field := ["Michelangelo, Mutant BFF", "Bear Cub"], hand := ["Saved by the Shell"], theirs := ["Gleaming Barrier", "Gleaming Barrier"] }
    [.attack ["Bear Cub"], .wait .declareBlockers, .cast "Saved by the Shell", .pick ["Bear Cub"], .wait .main2]
    (fun r => [r.life 1 == 20, r.pt "Bear Cub" == some (3, 3)])
    [.block [("Gleaming Barrier", "Bear Cub"), ("Gleaming Barrier", "Bear Cub")]],
  p "Ruling: Michelangelo and a creature that enters with counters" { field := ["Michelangelo, Weirdness to 11", "Bear Cub"], hand := ["Unsummon", "Putrid Pals"] }
    (gone ++ [.cast "Putrid Pals"]) fun r => [r.pt "Putrid Pals" == some (6, 6)],
  p "Ruling: Michelangelo and a creature that enters without counters" { field := ["Michelangelo, Weirdness to 11"], hand := ["Putrid Pals"] } [.cast "Putrid Pals"]
    fun r => [r.pt "Putrid Pals" == some (3, 3)],
  p "Ruling: Michelangelo and Doubling Season" { field := ["Michelangelo, Weirdness to 11", "Doubling Season", "Bear Cub"], hand := ["Saved by the Shell"] }
    [.cast "Saved by the Shell", .pick ["Bear Cub"], .pick ["Michelangelo, Weirdness to 11", "Doubling Season"]] fun r => [r.pt "Bear Cub" == some (6, 6)],
  p "Ruling: Doubling Season and Michelangelo" { field := ["Michelangelo, Weirdness to 11", "Doubling Season", "Bear Cub"], hand := ["Saved by the Shell"] }
    [.cast "Saved by the Shell", .pick ["Bear Cub"], .pick ["Doubling Season", "Michelangelo, Weirdness to 11"]] fun r => [r.pt "Bear Cub" == some (5, 5)],
  -- {X} is 0 in the library: 4 + 2
  p "Ruling: Michelangelo's Technique and an X" { hand := ["Michelangelo's Technique"], library := ["Michelangelo, Improviser", "Mutagen Man, Living Ooze"] }
    [.cast "Michelangelo's Technique", .pick ["Michelangelo, Improviser"], .pick ["Mutagen Man, Living Ooze"]]
    fun r => [onField r "Michelangelo, Improviser" == 1, onField r "Mutagen Man, Living Ooze" == 1, onField r "Mutagen" == 0],
  p "Ruling: Novel Nunchaku's target is gone" { field := ["Bear Cub"], hand := ["Novel Nunchaku"], theirs := ["Savannah Lions"], theirHand := ["Unsummon"] }
    [.cast "Novel Nunchaku", .pick ["Bear Cub"]] (fun r => [onField r "Savannah Lions" == 1, onField r "Novel Nunchaku" == 1, inHand r "Bear Cub" == 1])
    [.once "Novel Nunchaku", .cast "Unsummon", .pick ["Bear Cub"]],
  p "Ruling: Party Dude's bonus stays" { field := ["Party Dude", "Bear Cub"], hand := ["Opt", "Stab"], theirs := ["Savannah Lions"] }
    [.use "Party Dude", .resolve, .use "Party Dude", .resolve, .attack ["Bear Cub"], .pick ["Bear Cub"], .resolve, .wait .declareBlockers, .cast "Stab", .pick ["Savannah Lions"], .wait .endCombat]
    fun r => [r.life 1 == 16, r.pt "Bear Cub" == some (4, 4)],
  p "Ruling: menace and at most one blocker" { field := ["Rocksteady, Crash Courser", "Bebop, Warthog Warrior"], theirs := ["Gleaming Barrier", "Gleaming Barrier"] }
    [.attack ["Rocksteady, Crash Courser"], .wait .endCombat]
    (fun r => [r.life 1 == 13, r.has "Rocksteady, Crash Courser" .menace]) [.block [("Gleaming Barrier", "Rocksteady, Crash Courser")]],
  p "Ruling: Tenderize when your creature is gone" { field := ["Bear Cub"], hand := ["Tenderize"], theirs := ["Savannah Lions"], theirHand := ["Unsummon"] }
    [.cast "Tenderize", .pick ["Bear Cub"], .pick ["Savannah Lions"]] (fun r => [onField r "Savannah Lions" == 1, inHand r "Bear Cub" == 1])
    [.cast "Unsummon", .pick ["Bear Cub"]],
  p "Ruling: Venus grows before the end" { field := ["Venus, Torn Between Worlds"], theirs := ["Serra Angel"] } [.attack ["Venus, Torn Between Worlds"], .wait .main2]
    (fun r => [r.pt "Venus, Torn Between Worlds" == some (9, 9), yard r "Serra Angel" == 1]) [.block [("Serra Angel", "Venus, Torn Between Worlds")]] ]

def green : List Test := green1 ++ green2 ++ greenRulings

end MTG.Test.TMT
