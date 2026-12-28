import MTG.Test.LorwynRulings

/-! # Scenarios for Secrets of Strixhaven: black -/

namespace MTG.Test.SOS
open MTG.Cards

private def black1 : List Test := [
  p "Adventurous Eater" { hand := ["Adventurous Eater"], field := ["Bear Cub"] } [.cast "Adventurous Eater", .resolve, .cast "Have a Bite", .pick ["Bear Cub"]]
    fun r => [r.pt "Adventurous Eater" == some (3, 2), r.pt "Bear Cub" == some (3, 3), r.life 0 == 21, tappedLands r == 4],
  p "Arcane Omens with one color" { field := only ["Swamp"] 5, hand := ["Arcane Omens"], theirHand := ["Opt", "Stab", "Forest"], noLands := true }
    [.cast "Arcane Omens", .pick ["player 1"]] (fun r => [r.handSize 1 == 2, yard r "Stab" == 1]) [.pick ["Stab"]],
  p "Arcane Omens with four colors" { field := ["Swamp", "Forest", "Island", "Plains", "Plains"], hand := ["Arcane Omens"], theirHand := only ["Opt"] 6, noLands := true }
    [.cast "Arcane Omens", .pick ["player 1"]] fun r => [r.handSize 1 == 2, yard r "Opt" == 4],
  p "Arnyn, Deathbloom Botanist" { field := ["Arnyn, Deathbloom Botanist", "Savannah Lions", "Serra Angel"], hand := ["Stab", "Hero's Downfall"] }
    [.cast "Stab", .pick ["Savannah Lions"], .resolve, .cast "Hero's Downfall", .pick ["Serra Angel"]]
    fun r => [r.life 0 == 22, r.life 1 == 18, yard r "Serra Angel" == 1, r.has "Arnyn, Deathbloom Botanist" .deathtouch],
  p "Arnyn, Deathbloom Botanist and their creatures" { field := ["Arnyn, Deathbloom Botanist"], theirs := ["Savannah Lions"], hand := ["Stab"] }
    [.cast "Stab", .pick ["Savannah Lions"]] fun r => [r.life 0 == 20, yard r "Savannah Lions" == 1],
  p "Burrog Banemaker" { field := ["Burrog Banemaker"] } [.use "Burrog Banemaker", .use "Burrog Banemaker", .resolve]
    fun r => [r.pt "Burrog Banemaker" == some (3, 3), r.has "Burrog Banemaker" .deathtouch, tappedLands r == 4],
  p "Cheerful Osteomancer" { hand := ["Cheerful Osteomancer"], yard := ["Opt", "Bear Cub"] } [.cast "Cheerful Osteomancer", .resolve, .cast "Raise Dead", .pick ["Bear Cub"]]
    fun r => [r.pt "Cheerful Osteomancer" == some (4, 2), inHand r "Bear Cub" == 1, exiled r "Raise Dead" == 0, yard r "Raise Dead" == 0],
  p "Cost of Brilliance" { hand := ["Cost of Brilliance"], field := ["Bear Cub"] } [.cast "Cost of Brilliance", .pick ["player 0"], .pick ["Bear Cub"]]
    fun r => [r.handSize 0 == 2, r.life 0 == 18, r.pt "Bear Cub" == some (3, 3)],
  p "Cost of Brilliance without a creature" { hand := ["Cost of Brilliance"], field := ["Bear Cub"] } [.cast "Cost of Brilliance", .pick ["player 1"], .pick []]
    fun r => [r.handSize 1 == 2, r.life 1 == 18, r.pt "Bear Cub" == some (2, 2)],
  p "Decorum Dissertation" { hand := ["Decorum Dissertation"] }
    ([.cast "Decorum Dissertation", .pick ["player 0"]] ++ nextMain ++ [.yes, .pick ["player 1"]])
    fun r => [r.life 0 == 18, r.life 1 == 18, r.handSize 0 == 3, exiled r "Decorum Dissertation" == 1, tappedLands r == 0],
  p "Dissection Practice" { hand := ["Dissection Practice"], field := ["Bear Cub"], theirs := ["Savannah Lions", "Swab Goblin"] }
    [.cast "Dissection Practice", .pick ["Bear Cub"], .pick ["Savannah Lions"]]
    fun r => [r.life 0 == 21, r.life 1 == 19, r.pt "Bear Cub" == some (3, 3), yard r "Savannah Lions" == 1],
  p "Dissection Practice without creatures" { hand := ["Dissection Practice"], theirs := ["Savannah Lions"] }
    [.cast "Dissection Practice", .pick [], .pick []] fun r => [r.life 0 == 21, r.life 1 == 19, onField r "Savannah Lions" == 1],
  p "Emeritus of Woe" { hand := ["Emeritus of Woe"], library := ["Opt", "Serra Angel"] }
    [.cast "Emeritus of Woe", .resolve, .cast "Demonic Tutor", .pick ["Serra Angel"]]
    fun r => [r.pt "Emeritus of Woe" == some (5, 4), inHand r "Serra Angel" == 1, exiled r "Demonic Tutor" == 0],
  p "Emeritus of Woe when two creatures died" { field := ["Emeritus of Woe", "Savannah Lions"], hand := ["Stab", "Stab"], theirs := ["Bear Cub"] }
    [.cast "Stab", .pick ["Bear Cub"], .resolve, .cast "Stab", .pick ["Savannah Lions"], .resolve, .wait .endStep, .resolve]
    fun r => [yard r "Bear Cub" == 1, yard r "Savannah Lions" == 1, exiled r "Demonic Tutor" == 1],
  p "Emeritus of Woe when one creature died" { field := ["Emeritus of Woe"], hand := ["Stab"], theirs := ["Bear Cub"] }
    [.cast "Stab", .pick ["Bear Cub"], .resolve, .wait .endStep, .resolve] fun r => [yard r "Bear Cub" == 1, exiled r "Demonic Tutor" == 0],
  p "End of the Hunt" { hand := ["End of the Hunt"], theirs := ["Bear Cub", "Serra Angel", "Phyrexian Arena"] } [.cast "End of the Hunt"]
    (fun r => [exiled r "Serra Angel" == 1, onField r "Bear Cub" == 1]) [.pick ["Bear Cub", "Serra Angel"]],
  p "End of the Hunt with a tie" { hand := ["End of the Hunt"], theirs := ["Bear Cub", "Swab Goblin", "Savannah Lions"] } [.cast "End of the Hunt"]
    (fun r => [exiled r "Swab Goblin" == 1, onField r "Bear Cub" == 1]) [.pick ["Swab Goblin"]],
  p "End of the Hunt and a planeswalker" { hand := ["End of the Hunt"], theirs := ["Bear Cub", "Ajani, Caller of the Pride"] } [.cast "End of the Hunt"]
    (fun r => [exiled r "Ajani, Caller of the Pride" == 1, onField r "Bear Cub" == 1]) (fix := withCounters "Ajani, Caller of the Pride" .loyalty 4),
  p "Eternal Student" { yard := ["Eternal Student"] } [.wait .main2, .use "Eternal Student"]
    fun r => [exiled r "Eternal Student" == 1, onField r "Inkling" == 2, r.has "Inkling" .flying, tappedLands r == 2],
  p "Eternal Student on the battlefield" { field := ["Eternal Student"], theirs := ["Serra Angel"] } [.attack ["Eternal Student"], .wait .endCombat]
    fun r => [r.life 1 == 16, r.pt "Eternal Student" == some (4, 2)],
  p "Foolish Fate" { hand := ["Foolish Fate"], theirs := ["Bear Cub"] } [.cast "Foolish Fate", .pick ["Bear Cub"]] fun r => [yard r "Bear Cub" == 1, r.life 1 == 20],
  p "Foolish Fate after gaining life" { hand := ["Foolish Fate", "Moment of Triumph"], theirs := ["Bear Cub"], field := ["Savannah Lions"] }
    [.cast "Moment of Triumph", .pick ["Savannah Lions"], .resolve, .cast "Foolish Fate", .pick ["Bear Cub"]] fun r => [yard r "Bear Cub" == 1, r.life 1 == 17, r.life 0 == 22],
  p "Forum Necroscribe" { field := ["Forum Necroscribe"], hand := ["Stab"], yard := ["Serra Angel", "Opt"], theirs := ["Bear Cub"] }
    [.cast "Stab", .pick ["Bear Cub"], .pick ["Serra Angel"]] fun r => [onField r "Serra Angel" == 1, yard r "Bear Cub" == 1],
  p "Forum Necroscribe, ward" { field := ["Forum Necroscribe"], theirHand := ["Unsummon", "Opt"] } []
    (fun r => [inHand r "Forum Necroscribe" == 1, yard r "Opt" == 1]) [.cast "Unsummon", .pick ["Forum Necroscribe"], .yes, .pick ["Opt"]],
  p "Grave Researcher" { field := ["Grave Researcher"], yard := ["Savannah Lions", "Swab Goblin"], library := ["Bear Cub"], theirYard := ["Serra Angel"] }
    ([.wait .endStep, .wait .upkeep true, .pick ["Bear Cub"], .wait .main1 true, .cast "Reanimate", .pick ["Serra Angel"]])
    fun r => [r.count .battlefield "Serra Angel" (some 0) == 1, r.life 0 == 15, yard r "Bear Cub" == 1],
  p "Grave Researcher with a small graveyard" { field := ["Grave Researcher"], yard := ["Savannah Lions", "Swab Goblin", "Opt"], library := ["Bear Cub"] }
    ([.wait .endStep, .wait .upkeep true, .pick [], .wait .main1 true]) fun r => [exiled r "Reanimate" == 0, inHand r "Bear Cub" == 1],
  p "Last Gasp" { hand := ["Last Gasp"], theirs := ["Bear Cub"], field := ["Serra Angel"] } [.cast "Last Gasp", .pick ["Bear Cub"]] fun r => [yard r "Bear Cub" == 1],
  p "Lecturing Scornmage" { field := ["Lecturing Scornmage"], hand := ["Stab", "Opt"], theirs := ["Bear Cub"] }
    [.cast "Opt", .resolve, .cast "Stab", .pick ["Bear Cub"]] fun r => [r.pt "Lecturing Scornmage" == some (2, 2), r.counters "Lecturing Scornmage" .p1p1 == 1],
  p "Leech Collector" { field := ["Leech Collector", "Bear Cub"], hand := ["Moment of Triumph", "Moment of Triumph"] }
    [.cast "Moment of Triumph", .pick ["Bear Cub"], .resolve, .cast "Bloodletting", .resolve, .cast "Moment of Triumph", .pick ["Bear Cub"]]
    fun r => [r.life 1 == 18, r.life 0 == 24, exiled r "Bloodletting" == 0],
  p "Masterful Flourish" { field := ["Bear Cub"], hand := ["Masterful Flourish"], theirHand := ["Hero's Downfall"] } [.cast "Masterful Flourish", .pick ["Bear Cub"], .resolve, .wait .main2]
    (fun r => [r.pt "Bear Cub" == some (3, 2), onField r "Bear Cub" == 1, yard r "Hero's Downfall" == 1]) [.wait .beginCombat, .cast "Hero's Downfall", .pick ["Bear Cub"]],
  p "Melancholic Poet" { field := ["Melancholic Poet"], hand := ["Stab", "Boltwave"], theirs := ["Bear Cub"] }
    [.cast "Boltwave", .resolve, .cast "Stab", .pick ["Bear Cub"]] fun r => [r.life 0 == 21, r.life 1 == 16] ]

private def black2 : List Test := [
  p "Moseo, Vein's New Dean" { hand := ["Moseo, Vein's New Dean", "Moment of Triumph"], yard := ["Bear Cub", "Brazen Scourge", "Opt"] }
    [.cast "Moseo, Vein's New Dean", .resolve, .cast "Moment of Triumph", .pick ["Pest"], .resolve, .wait .endStep, .pick ["Brazen Scourge", "Bear Cub"], .resolve]
    fun r => [r.has "Moseo, Vein's New Dean" .flying, onField r "Pest" == 1, onField r "Bear Cub" == 1, yard r "Brazen Scourge" == 1],
  p "Moseo, Vein's New Dean without life gained" { field := ["Moseo, Vein's New Dean"], yard := ["Bear Cub"] } [.wait .endStep, .resolve] fun r => [yard r "Bear Cub" == 1],
  p "a Pest attacks" { hand := ["Moseo, Vein's New Dean"] } ([.cast "Moseo, Vein's New Dean"] ++ nextMain ++ [.attack ["Pest"], .wait .endCombat])
    fun r => [r.life 0 == 21, r.life 1 == 19],
  p "Poisoner's Apprentice" { hand := ["Poisoner's Apprentice", "Moment of Triumph"], field := ["Bear Cub"], theirs := ["Serra Angel"] }
    [.cast "Moment of Triumph", .pick ["Bear Cub"], .resolve, .cast "Poisoner's Apprentice", .pick ["Bear Cub", "Serra Angel"]] fun r => [yard r "Serra Angel" == 1],
  p "Poisoner's Apprentice without life gained" { hand := ["Poisoner's Apprentice"], theirs := ["Bear Cub"] }
    [.cast "Poisoner's Apprentice", .pick ["Bear Cub"]] fun r => [r.pt "Bear Cub" == some (2, 2), onField r "Poisoner's Apprentice" == 1],
  p "Postmortem Professor" { field := ["Postmortem Professor"], theirs := ["Bear Cub"] } [.attack ["Postmortem Professor"], .wait .endCombat]
    fun r => [r.life 1 == 17, r.life 0 == 21, !canBlock r "Postmortem Professor" "Bear Cub"],
  p "Postmortem Professor comes back" { yard := ["Postmortem Professor", "Opt", "Bear Cub"] } [.use "Postmortem Professor", .pick ["Bear Cub", "Opt"]]
    fun r => [onField r "Postmortem Professor" == 1, exiled r "Opt" == 1, yard r "Bear Cub" == 1, tappedLands r == 2],
  p "Postmortem Professor with no spell to exile" { yard := ["Postmortem Professor", "Bear Cub"] } [.use "Postmortem Professor", .wait .main2]
    fun r => [yard r "Postmortem Professor" == 1, yard r "Bear Cub" == 1],
  p "Pox Plague" { field := (only ["Swamp"] 5 ++ ["Bear Cub"]), life := 21, hand := ["Pox Plague", "Opt", "Stab", "Forest"], theirs := ["Savannah Lions", "Swab Goblin", "Serra Angel"], theirHand := ["Opt"], noLands := true }
    [.cast "Pox Plague", .pick ["Stab"], .pick ["Swamp", "Swamp", "Swamp"]]
    (fun r => [r.life 0 == 11, r.life 1 == 10, r.handSize 0 == 2, yard r "Stab" == 1, r.handSize 1 == 1, onField r "Bear Cub" == 1, onField r "Swamp" == 2,
      yard r "Savannah Lions" == 1, onField r "Serra Angel" == 1]) [.pick ["Savannah Lions"]],
  p "Pull from the Grave" { hand := ["Pull from the Grave"], yard := ["Bear Cub", "Serra Angel", "Opt", "Savannah Lions"] } [.cast "Pull from the Grave", .pick ["Bear Cub", "Serra Angel"]]
    fun r => [r.handSize 0 == 2, yard r "Savannah Lions" == 1, r.life 0 == 22],
  p "Pull from the Grave without targets" { hand := ["Pull from the Grave"], yard := ["Bear Cub"] } [.cast "Pull from the Grave", .pick []] fun r => [r.handSize 0 == 0, r.life 0 == 22],
  p "Rabid Attack" { hand := ["Rabid Attack", "Stab"], field := ["Bear Cub", "Savannah Lions", "Swab Goblin"] }
    [.cast "Rabid Attack", .pick ["Bear Cub", "Savannah Lions"], .resolve, .cast "Stab", .pick ["Bear Cub"]]
    fun r => [r.pt "Savannah Lions" == some (3, 1), r.pt "Swab Goblin" == some (2, 2), yard r "Bear Cub" == 1, r.handSize 0 == 1],
  p "Ral Zarek, Guest Lecturer surveils" { hand := ["Ral Zarek, Guest Lecturer"], library := ["Opt", "Stab", "Forest"] }
    [.cast "Ral Zarek, Guest Lecturer", .resolve, .use "Ral Zarek, Guest Lecturer" 0, .pick ["Opt", "Stab"]]
    fun r => [r.counters "Ral Zarek, Guest Lecturer" .loyalty == 4, yard r "Opt" == 1, yard r "Stab" == 1],
  p "Ral Zarek, Guest Lecturer discards" { field := ["Ral Zarek, Guest Lecturer"], hand := ["Opt"], theirHand := ["Stab", "Forest"] }
    [.use "Ral Zarek, Guest Lecturer" 1, .pick ["player 0", "player 1"]]
    (fun r => [r.counters "Ral Zarek, Guest Lecturer" .loyalty == 2, yard r "Opt" == 1, yard r "Forest" == 1, inHand r "Stab" 1 == 1]) [.pick ["Forest"]]
    (withCounters "Ral Zarek, Guest Lecturer" .loyalty 3),
  p "Ral Zarek, Guest Lecturer returns a creature" { field := ["Ral Zarek, Guest Lecturer"], yard := ["Serra Angel", "Bear Cub"] }
    [.use "Ral Zarek, Guest Lecturer" 2, .pick ["Serra Angel", "Bear Cub"]]
    (fun r => [r.counters "Ral Zarek, Guest Lecturer" .loyalty == 1, onField r "Bear Cub" == 1, yard r "Serra Angel" == 1])
    (fix := withCounters "Ral Zarek, Guest Lecturer" .loyalty 3),
  p "Ral Zarek, Guest Lecturer flips coins" { field := ["Ral Zarek, Guest Lecturer"] }
    ([.use "Ral Zarek, Guest Lecturer" 2, .roll 2, .roll 1, .roll 2, .roll 1, .roll 1] ++ nextMain ++ nextMain ++ [.wait .endStep, .wait .upkeep])
    (fun r => [r.game.turn == 8, r.game.active == 1]) (fix := withCounters "Ral Zarek, Guest Lecturer" .loyalty 8),
  p "Scathing Shadelock" { field := ["Scathing Shadelock", "Bear Cub"], theirs := ["Serra Angel"] }
    (nextMain ++ [.resolve, .cast "Venomous Words", .pick ["Bear Cub"], .resolve, .attack ["Bear Cub"], .wait .endCombat])
    (fun r => [yard r "Serra Angel" == 1, yard r "Bear Cub" == 1, exiled r "Venomous Words" == 0]) [.block [("Serra Angel", "Bear Cub")]],
  p "Venomous Words" { field := ["Scathing Shadelock"] } (nextMain ++ [.resolve, .cast "Venomous Words", .pick ["Scathing Shadelock"]])
    fun r => [r.pt "Scathing Shadelock" == some (6, 6), r.has "Scathing Shadelock" .deathtouch],
  p "Scheming Silvertongue" { field := ["Scheming Silvertongue"], hand := ["Moment of Triumph"] }
    [.cast "Moment of Triumph", .pick ["Scheming Silvertongue"], .wait .main2, .resolve, .cast "Sign in Blood", .pick ["player 1"]]
    fun r => [r.life 0 == 22, r.life 1 == 18, r.handSize 1 == 2, r.has "Scheming Silvertongue" .flying],
  p "Scheming Silvertongue after gaining 1 life" { field := ["Scheming Silvertongue"] } [.attack ["Scheming Silvertongue"], .wait .main2, .resolve]
    fun r => [r.life 0 == 21, r.life 1 == 19, exiled r "Sign in Blood" == 0],
  p "Send in the Pest" { hand := ["Send in the Pest", "Opt"], theirHand := ["Stab", "Forest"] } [.cast "Send in the Pest"]
    (fun r => [yard r "Forest" == 1, r.handSize 1 == 1, r.handSize 0 == 1, r.pt "Pest" == some (1, 1)]) [.pick ["Forest"]],
  p "Sneering Shadewriter" { hand := ["Sneering Shadewriter"] } [.cast "Sneering Shadewriter"] fun r => [r.life 0 == 22, r.life 1 == 18, r.has "Sneering Shadewriter" .flying],
  p "Tragedy Feaster" { field := ["Tragedy Feaster"] } [.wait .endStep, .pick ["Forest"], .resolve]
    fun r => [r.pt "Tragedy Feaster" == some (7, 6), r.has "Tragedy Feaster" .trample, landCount r == 14, yard r "Forest" == 1],
  p "Tragedy Feaster after gaining life" { field := ["Tragedy Feaster"], hand := ["Moment of Triumph"] }
    [.cast "Moment of Triumph", .pick ["Tragedy Feaster"], .wait .endStep, .resolve] fun r => [landCount r == 15, onField r "Tragedy Feaster" == 1],
  p "Tragedy Feaster, ward" { field := ["Tragedy Feaster"], theirHand := ["Hero's Downfall"] } []
    (fun r => [onField r "Tragedy Feaster" == 1, yard r "Hero's Downfall" == 1]) [.cast "Hero's Downfall", .pick ["Tragedy Feaster"], .yes],
  p "Ulna Alley Shopkeep" { field := ["Ulna Alley Shopkeep"] } [] fun r => [r.pt "Ulna Alley Shopkeep" == some (2, 3), r.has "Ulna Alley Shopkeep" .menace],
  p "Ulna Alley Shopkeep after gaining life" { field := ["Ulna Alley Shopkeep", "Bear Cub"], hand := ["Moment of Triumph"] } [.cast "Moment of Triumph", .pick ["Bear Cub"]]
    fun r => [r.pt "Ulna Alley Shopkeep" == some (4, 3)],
  p "Wander Off" { hand := ["Wander Off"], theirs := ["Serra Angel"] } [.cast "Wander Off", .pick ["Serra Angel"]] fun r => [exiled r "Serra Angel" == 1],
  p "Withering Curse" { hand := ["Withering Curse"], field := ["Bear Cub"], theirs := ["Serra Angel"] } [.cast "Withering Curse"]
    fun r => [yard r "Bear Cub" == 1, r.pt "Serra Angel" == some (2, 2)],
  p "Withering Curse after gaining life" { hand := ["Withering Curse", "Moment of Triumph"], field := ["Bear Cub"], theirs := ["Serra Angel"] }
    [.cast "Moment of Triumph", .pick ["Bear Cub"], .resolve, .cast "Withering Curse"] fun r => [yard r "Bear Cub" == 1, yard r "Serra Angel" == 1] ]

def black : List Test := black1 ++ black2

end MTG.Test.SOS
