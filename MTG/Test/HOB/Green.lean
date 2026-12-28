import MTG.Test.HOB.Common

/-! # Scenarios for The Hobbit: green cards -/

namespace MTG.Test.HOB
open MTG.Cards

private def first : List Test := [
  p "Attercop" { field := ["Attercop"], hand := ["Forest"] } [.play "Forest"] fun r => [r.pt "Attercop" == some (3, 2), r.has "Attercop" .reach, r.has "Attercop" .deathtouch],
  p "Bejeweled Warg, counter" { field := ["Bejeweled Warg", "Wargling", "Bear Cub"] } [.attack ["Bejeweled Warg"], .pick ["mode 0"], .pick ["Bear Cub", "Wargling"], .wait .endCombat]
    fun r => [r.pt "Wargling" == some (3, 3), r.pt "Bear Cub" == some (2, 2), r.life 1 == 17],
  p "Bejeweled Warg, Treasure" { field := ["Bejeweled Warg"], theirs := ["Savannah Lions"] } [.attack ["Bejeweled Warg"], .num 2, .pick ["mode 1"], .wait .endCombat]
    (fun r => [onField r "Treasure" == 1, r.life 1 == 18]) [.block [("Savannah Lions", "Bejeweled Warg")]],
  p "Beorn, Reluctant Host" { field := ["Beorn, Reluctant Host"], theirs := ["Bear Cub"] } [.attack ["Beorn, Reluctant Host"], .num 3, .wait .endCombat]
    (fun r => [r.life 1 == 17, yard r "Bear Cub" == 1]) [.block [("Bear Cub", "Beorn, Reluctant Host")]],
  p "Till and Tend" { hand := ["Beorn, Reluctant Host", "Forest", "Island"] } [.play "Forest", .cast "Beorn, Reluctant Host" 1, .resolve, .play "Island"]
    fun r => [landCount r == 17, away r "Till and Tend"],
  p "Beorn the Fierce" { field := ["Beorn the Fierce", "Bear Cub", "Savannah Lions"] } [.wait .beginCombat, .pick ["Savannah Lions"], .resolve]
    fun r => [r.pt "Bear Cub" == some (4, 4), r.pt "Savannah Lions" == some (4, 3), r.has "Savannah Lions" .trample, hasType r "Savannah Lions" .bear, hasType r "Savannah Lions" .cat,
      r.handSize 0 == 2, r.pt "Beorn the Fierce" == some (6, 6)],
  p "Beorn the Fierce and two Bears" { field := ["Beorn the Fierce", "Bear Cub"] } [.wait .beginCombat, .pick ["Bear Cub"], .resolve] fun r => [r.handSize 0 == 0, r.has "Bear Cub" .trample],
  p "Beorn's Hospitality" { field := ["Beorn's Hospitality", "Bear Cub"], hand := ["Forest"] } [.play "Forest", .pick ["Bear Cub"]] fun r => [r.pt "Bear Cub" == some (3, 3)],
  p "Beorn's Hospitality becomes a Bear" { field := ["Beorn's Hospitality"], hand := ["Forest"] } [.use "Beorn's Hospitality", .resolve, .play "Forest", .pick ["Beorn's Hospitality"]]
    fun r => [r.pt "Beorn's Hospitality" == some (17, 17), isType r "Beorn's Hospitality" .enchantment, hasType r "Beorn's Hospitality" .bear],
  p "Boughside Wanderers" { hand := ["Boughside Wanderers", "Forest"], library := ["Opt", "Bear Cub", "Stab", "Island", "Boltwave"] } [.cast "Boughside Wanderers", .pick ["Opt", "Bear Cub"], .resolve, .play "Forest"]
    fun r => [inHand r "Bear Cub" == 1, onTop r 1 == ["Boltwave"], r.pt "Boughside Wanderers" == some (6, 6), inLibrary r "Opt" == 1],
  p "Cantankerous Keepers" { field := ["Llanowar Elves", "Mirkwood Meditator"], hand := ["Cantankerous Keepers"], library := ["Dwynen's Elite", "Bear Cub", "Druid of the Cowl", "Opt", "Stab"] } [.cast "Cantankerous Keepers"]
    fun r => [inHand r "Dwynen's Elite" == 1, inHand r "Druid of the Cowl" == 1, yardSize r 0 == 2, tappedLands r == 4],
  p "Dancing from Dark to Dawn, creature" { field := ["Dancing from Dark to Dawn", "Savannah Lions"], hand := ["Serra Angel"] } [.cast "Serra Angel", .pick ["Savannah Lions"]] fun r => [r.pt "Savannah Lions" == some (7, 6)],
  p "Dancing from Dark to Dawn, land" { field := ["Dancing from Dark to Dawn"], hand := ["Forest"] } [.play "Forest"] fun r => [r.pt "Bear" == some (2, 2)],
  p "Down in the Valley I" { hand := ["Down in the Valley"], library := ["Opt", "Island"] } [.cast "Down in the Valley", .pick ["Island"]] fun r => [inHand r "Island" == 1],
  p "Down in the Valley II" { field := ["Down in the Valley"], hand := ["Forest"] } (nextMain ++ [.resolve, .play "Forest"]) (fun r => [r.pt "Elf" == some (1, 1)]) (fix := withCounters "Down in the Valley" .lore 1),
  p "Down in the Valley III" { field := ["Down in the Valley", "Llanowar Elves", "Bear Cub"] } (nextMain ++ [.resolve])
    (fun r => [r.pt "Llanowar Elves" == some (2, 1), r.has "Llanowar Elves" .vigilance, r.pt "Bear Cub" == some (2, 2)]) (fix := withCounters "Down in the Valley" .lore 2),
  p "Down in the Valley IV" { field := ["Down in the Valley", "Llanowar Elves"] } (nextMain ++ [.resolve, .attack ["Llanowar Elves"], .wait .endCombat])
    (fun r => [r.life 1 == 18, !r.tapped "Llanowar Elves", yard r "Down in the Valley" == 1]) (fix := withCounters "Down in the Valley" .lore 3),
  p "Galion, Elvenking's Butler" { field := ["Galion, Elvenking's Butler", "Savannah Lions"] } [.attack ["Galion, Elvenking's Butler", "Savannah Lions"], .pick ["Savannah Lions"], .wait .endCombat]
    fun r => [r.life 1 == 12, r.pt "Savannah Lions" == some (4, 4)],
  p "Gigantic Big Bear" { hand := ["Gigantic Big Bear"], theirHand := ["Cancel", "Stab"] } [.cast "Gigantic Big Bear", .resolve, .attack ["Gigantic Big Bear"], .wait .endCombat]
    (fun r => [r.life 1 == 10, yard r "Cancel" == 1, r.has "Gigantic Big Bear" .hexproof]) [.cast "Cancel", .pick ["Gigantic Big Bear"]],
  p "Guardian of the Halls" { field := ["Guardian of the Halls"] } [.use "Guardian of the Halls"] fun r => [r.pt "Guardian of the Halls" == some (5, 5), r.has "Guardian of the Halls" .trample, tappedLands r == 7]]

private def second : List Test := [
  p "Little Bear and a Bear" { field := ["Bear Cub"], hand := ["Little Bear"] } [.attack ["Bear Cub"], .wait .endCombat, .cast "Little Bear", .pick ["Bear Cub"]] fun r => [!r.tapped "Bear Cub", r.pt "Bear Cub" == some (3, 3)],
  p "Little Bear and a Cat" { field := ["Savannah Lions"], hand := ["Little Bear"] } [.attack ["Savannah Lions"], .wait .endCombat, .cast "Little Bear", .pick ["Savannah Lions"]]
    fun r => [!r.tapped "Savannah Lions", r.pt "Savannah Lions" == some (2, 1)],
  p "Mirkwood Pathmaker" { field := ["Mirkwood Pathmaker"], hand := ["Forest"], theirHand := ["Forest"] } [.play "Forest"] fun r => [r.pt "Mirkwood Pathmaker" == some (16, 16)],
  p "Nasty Little Rabbit" { field := ["Nasty Little Rabbit", "Serra Angel"] } [.wait .endCombat] fun r => [r.pt "Nasty Little Rabbit" == some (2, 3)],
  p "Nasty Little Rabbit alone" { field := ["Nasty Little Rabbit"], theirs := ["Serra Angel"] } [.wait .endCombat] fun r => [r.pt "Nasty Little Rabbit" == some (1, 2)],
  p "The Notary Hobbits" { hand := ["The Notary Hobbits"] } [.cast "The Notary Hobbits"] fun r => [onField r "The Notary Hobbits" == 3, r.pt "The Notary Hobbits" == some (1, 1)],
  p "The Notary Hobbits' mana" { field := ["The Notary Hobbits", "Bilbo, Luckwearer"] } [.special "use The Notary Hobbits"] fun r => [floating r == 2, r.tapped "The Notary Hobbits"],
  p "Old Fat Spider" { field := ["Old Fat Spider"], theirs := ["Bear Cub", "Serra Angel"], theirHand := ["Hero's Downfall"] } [.attack ["Old Fat Spider"], .wait .main2]
    (fun r => [r.life 1 == 14, !canBlock r "Bear Cub" "Old Fat Spider", canBlock r "Serra Angel" "Old Fat Spider", r.has "Old Fat Spider" .reach]),
  p "Old Fat Spider as a target" { field := ["Old Fat Spider"], theirHand := ["Hero's Downfall"] } [] (fun r => [r.handSize 0 == 1, yard r "Old Fat Spider" == 1]) [.cast "Hero's Downfall", .pick ["Old Fat Spider"]],
  p "Old Fat Spider and your own spell" { field := ["Old Fat Spider"], hand := ["Giant Growth"] } [.cast "Giant Growth", .pick ["Old Fat Spider"]] fun r => [r.handSize 0 == 0, r.pt "Old Fat Spider" == some (9, 10)],
  p "Ordinary Bear" { field := ["Ordinary Bear"], theirs := ["Serra Angel"] } [.attack ["Ordinary Bear"], .wait .endCombat] (fun r => [yard r "Serra Angel" == 1, damageOn r "Ordinary Bear" == [4]]) [.block [("Serra Angel", "Ordinary Bear")]],
  p "Part in Friendship" { field := ["Part in Friendship", "Savannah Lions"], hand := ["Stab"], library := ["Opt", "Forest", "Serra Angel", "Boltwave"] } [.cast "Stab", .pick ["Savannah Lions"]]
    fun r => [onField r "Serra Angel" == 1, onTop r 1 == ["Boltwave"], inLibrary r "Opt" == 1],
  p "Part in Friendship and a big creature" { field := ["Part in Friendship", "Savannah Lions", "Swamp"], hand := ["Stab"], library := ["Forest", "Bear Cub", "Boltwave"], noLands := true } [.cast "Stab", .pick ["Savannah Lions"]]
    fun r => [inHand r "Bear Cub" == 1, onField r "Bear Cub" == 0, onTop r 1 == ["Boltwave"]],
  p "Part in Friendship, once each turn" { field := ["Part in Friendship", "Savannah Lions", "Healer's Hawk"], hand := ["Stab", "Stab"], library := ["Bear Cub", "Serra Angel"] }
    [.cast "Stab", .pick ["Savannah Lions"], .resolve, .cast "Stab", .pick ["Healer's Hawk"]] fun r => [onField r "Bear Cub" == 1, onTop r 1 == ["Serra Angel"]],
  p "Quarrel" { field := ["Serra Angel"], hand := ["Quarrel"], theirs := ["Ordinary Bear"] } [.cast "Quarrel", .pick ["Serra Angel"], .pick ["Ordinary Bear"]] fun r => [damageOn r "Ordinary Bear" == [4], damageOn r "Serra Angel" == [0]],
  p "Radagast of Rhosgobel" { field := ["Radagast of Rhosgobel"], hand := ["Serra Angel", "Ordinary Bear"] } [.cast "Serra Angel", .resolve, .cast "Ordinary Bear"] fun r => [tappedLands r == 7],
  p "Radagast of Rhosgobel lends flash" { field := ["Radagast of Rhosgobel"], hand := ["Serra Angel"] } [.wait .upkeep, .cast "Serra Angel"] fun r => [tappedLands r == 3, r.game.turn == 6],
  p "Radagast lends flash once" { field := ["Radagast of Rhosgobel"], hand := ["Serra Angel", "Bear Cub"] } [.wait .upkeep, .cast "Serra Angel", .resolve, .cast "Bear Cub"] fun r => [onField r "Bear Cub" == 1, r.game.turn == 7, tappedLands r == 1],
  p "Through the Forest Gate" { hand := ["Through the Forest Gate"], library := ["Forest", "Opt", "Island"] } [.cast "Through the Forest Gate", .pick ["Forest", "Island"]]
    fun r => [landCount r == 17, tappedLands r == 10, r.life 0 == 28, inLibrary r "Opt" == 1],
  p "Troll Negotiations" { field := ["Bear Cub"], hand := ["Troll Negotiations"], theirs := ["Serra Angel"] } [.cast "Troll Negotiations", .pick ["Bear Cub"], .pick ["Serra Angel"]] fun r => [yard r "Serra Angel" == 1, yard r "Bear Cub" == 1],
  p "Troll Negotiations and a weaker creature" { field := ["Bear Cub"], hand := ["Troll Negotiations"], theirs := ["Savannah Lions"] } [.cast "Troll Negotiations", .pick ["Bear Cub"], .pick ["Savannah Lions"]]
    fun r => [yard r "Savannah Lions" == 1, r.pt "Bear Cub" == some (4, 4), damageOn r "Bear Cub" == [2]],
  p "Warg Tactics, flying" { hand := ["Warg Tactics"], theirs := ["Bear Cub", "Serra Angel"] } [.cast "Warg Tactics", .pick ["mode 0"], .pick ["Bear Cub", "Serra Angel"]] fun r => [yard r "Serra Angel" == 1, onField r "Bear Cub" == 1],
  p "Warg Tactics, counter" { field := ["Bear Cub"], hand := ["Warg Tactics"] } [.cast "Warg Tactics", .pick ["mode 1"], .pick ["Bear Cub"]] fun r => [r.pt "Bear Cub" == some (3, 3), r.has "Bear Cub" .trample, r.has "Bear Cub" .hexproof],
  p "Wargling" { field := ["Wargling", "Serra Angel"] } [.attack ["Wargling"], .wait .endCombat] fun r => [r.pt "Wargling" == some (3, 2), r.has "Serra Angel" .trample, r.has "Wargling" .trample, r.life 1 == 17],
  p "Wargling without strength" { field := ["Wargling", "Bear Cub"] } [.attack ["Wargling"], .wait .endCombat] fun r => [r.pt "Wargling" == some (2, 2), !r.has "Bear Cub" .trample],
  p "Wilderland Scrounger" { field := ["Wilderland Scrounger", "Serra Angel"] } [.attack ["Wilderland Scrounger"], .wait .endCombat] fun r => [r.pt "Wilderland Scrounger" == some (4, 7), r.pt "Serra Angel" == some (5, 5)],
  p "Wilderland Scrounger without strength" { field := ["Wilderland Scrounger"] } [.attack ["Wilderland Scrounger"], .wait .endCombat] fun r => [r.pt "Wilderland Scrounger" == some (3, 6), r.life 1 == 17],
  p "Wood Elves" { hand := ["Wood Elves"], library := ["Island", "Forest"] } [.cast "Wood Elves", .pick ["Island", "Forest"]] fun r => [landCount r == 16, tappedLands r == 3, inLibrary r "Forest" == 0],
  p "Woodland Weavemaster" { field := ["Woodland Weavemaster"], hand := ["Llanowar Elves", "Bear Cub"] } [.cast "Llanowar Elves", .resolve, .cast "Bear Cub"] fun r => [r.pt "Woodland Weavemaster" == some (2, 3), r.has "Woodland Weavemaster" .vigilance],
  p "Woodland Weavemaster's mana" { field := ["Woodland Weavemaster"], hand := ["Llanowar Elves"], noLands := true } [.cast "Llanowar Elves"] fun r => [onField r "Llanowar Elves" == 1],
  p "Woodland Weavemaster's mana and a Wolf" { field := ["Woodland Weavemaster"], hand := ["Nighthowl Pursuer", "Infestation Sage"], noLands := true } [.cast "Nighthowl Pursuer", .cast "Infestation Sage"]
    fun r => [inHand r "Nighthowl Pursuer" == 1, onField r "Infestation Sage" == 1]]

def green : List Test := first ++ second

end MTG.Test.HOB
