import MTG.Test.LorwynBlue

/-! # Scenarios for Lorwyn Eclipsed: black cards -/

namespace MTG.Test
open MTG.Cards

def lorwynBlack : List Test := [
  p "Auntie's Sentence, discard" { hand := ["Auntie's Sentence"], theirHand := ["Opt", "Serra Angel"], theirs := ["Bear Cub"] }
    [.cast "Auntie's Sentence", .pick ["mode 0"], .pick ["player 1"]] fun r => [yard r "Serra Angel" == 1, inHand r "Opt" 1 == 1],
  p "Auntie's Sentence, -2/-2" { hand := ["Auntie's Sentence"], theirs := ["Serra Angel"] } [.cast "Auntie's Sentence", .pick ["mode 1"], .pick ["Serra Angel"]]
    fun r => [r.pt "Serra Angel" == some (2, 2)],
  p "Barbed Bloodletter" { field := ["Bear Cub"], hand := ["Barbed Bloodletter"] } [.cast "Barbed Bloodletter", .pick ["Bear Cub"]]
    fun r => [r.pt "Bear Cub" == some (3, 4), r.has "Bear Cub" .wither],
  p "Bile-Vial Boggart" { field := ["Bile-Vial Boggart"], hand := ["Hero's Downfall"], theirs := ["Serra Angel"] }
    [.cast "Hero's Downfall", .pick ["Bile-Vial Boggart"], .pick ["Serra Angel"]] fun r => [r.pt "Serra Angel" == some (3, 3)],
  p "Bitterbloom Bearer" { field := ["Bitterbloom Bearer"] } nextMain fun r => [r.life 0 == 19, onField r "Faerie" == 1],
  p "Blight Rot" { hand := ["Blight Rot"], theirs := ["Sun-Dappled Celebrant"] } [.cast "Blight Rot", .pick ["Sun-Dappled Celebrant"]]
    fun r => [r.pt "Sun-Dappled Celebrant" == some (1, 2)],
  p "Blighted Blackthorn" { field := ["Serra Angel"], hand := ["Blighted Blackthorn"] } [.cast "Blighted Blackthorn", .yes, .pick ["Serra Angel"]]
    fun r => [r.pt "Serra Angel" == some (2, 2), r.handSize 0 == 1, r.life 0 == 19],
  p "Blighted Blackthorn attacks" { field := ["Blighted Blackthorn"] } [.attack ["Blighted Blackthorn"], .no, .wait .endCombat] fun r => [r.life 1 == 17, r.handSize 0 == 0],
  p "Bloodline Bidding" { hand := ["Bloodline Bidding"], yard := ["Swab Goblin", "Bear Cub", "Bile-Vial Boggart", "Changeling Wayfinder"], theirYard := ["Swab Goblin"] }
    [.cast "Bloodline Bidding", .pick ["Goblin"], .no] fun r => [onField r "Swab Goblin" == 1, onField r "Bile-Vial Boggart" == 1, onField r "Changeling Wayfinder" == 1, yard r "Bear Cub" == 1],
  p "Boggart Mischief" { field := ["Serra Angel"], hand := ["Boggart Mischief", "Hero's Downfall"] }
    [.cast "Boggart Mischief", .yes, .resolve, .cast "Hero's Downfall", .pick ["Goblin"]] fun r => [onField r "Goblin" == 1, r.life 0 == 21, r.life 1 == 19, r.pt "Serra Angel" == some (3, 3)],
  p "Boggart Prankster" { field := ["Boggart Prankster", "Swab Goblin"] } [.attack ["Swab Goblin"], .pick ["Swab Goblin"], .wait .endCombat] fun r => [r.life 1 == 17],
  p "Bogslither's Embrace" { field := ["Bear Cub"], hand := ["Bogslither's Embrace"], theirs := ["Serra Angel"] } [.cast "Bogslither's Embrace", .pick ["mode 0"], .pick ["Serra Angel"]]
    fun r => [exiled r "Serra Angel" == 1, r.pt "Bear Cub" == some (1, 1), tappedLands r == 2],
  p "Champion of the Weird" { hand := ["Champion of the Weird", "Swab Goblin"], theirs := ["Serra Angel"] }
    [.cast "Champion of the Weird", .pick ["Swab Goblin"], .resolve, .use "Champion of the Weird", .pick ["player 1"]]
    fun r => [r.life 0 == 19, r.pt "Champion of the Weird" == some (3, 3), r.pt "Serra Angel" == some (2, 2), exiled r "Swab Goblin" == 1],
  p "Creakwood Safewright" { field := ["Creakwood Safewright"], yard := ["Scarblade Scout"] } [.wait .endStep, .wait .upkeep]
    (fun r => [r.pt "Creakwood Safewright" == some (3, 3)]) (fix := withCounters "Creakwood Safewright" .m1m1 3),
  p "Creakwood Safewright without an Elf" { field := ["Creakwood Safewright"] } [.wait .endStep, .wait .upkeep]
    (fun r => [r.pt "Creakwood Safewright" == some (2, 2)]) (fix := withCounters "Creakwood Safewright" .m1m1 3),
  p "Darkness Descends" { field := ["Serra Angel"], hand := ["Darkness Descends"], theirs := ["Bear Cub", "Serra Angel"] } [.cast "Darkness Descends"]
    fun r => [yard r "Bear Cub" == 1, r.pt "Serra Angel" == some (2, 2)],
  p "Dawnhand Dissident surveils" { field := ["Dawnhand Dissident"], library := ["Opt"] } [.use "Dawnhand Dissident" 0, .pick ["Opt"]]
    fun r => [yard r "Opt" == 1, r.pt "Dawnhand Dissident" == some (0, 1)],
  p "Dawnhand Dissident" { field := ["Dawnhand Dissident", "Serra Angel", "Adept Watershaper"], yard := ["Bear Cub"] }
    [.use "Dawnhand Dissident" 1, .pick ["Bear Cub"], .pick ["Serra Angel"], .resolve, .cast "Bear Cub", .pick ["Serra Angel"], .pick ["Serra Angel"]]
    (fun r => [onField r "Bear Cub" == 1, r.pt "Serra Angel" == some (4, 4), r.pt "Adept Watershaper" == some (3, 4)]) (fix := withCounters "Adept Watershaper" .p1p1 1),
  p "Dawnhand Dissident without enough counters" { field := ["Dawnhand Dissident", "Serra Angel"], yard := ["Bear Cub"] }
    [.use "Dawnhand Dissident" 1, .pick ["Bear Cub"], .pick ["Serra Angel"], .resolve, .cast "Bear Cub"]
    fun r => [onField r "Bear Cub" == 0, exiled r "Bear Cub" == 1, r.pt "Serra Angel" == some (2, 2)],
  p "Dawnhand Eulogist" { hand := ["Dawnhand Eulogist"], library := ["Scarblade Scout", "Opt", "Stab"] } [.cast "Dawnhand Eulogist"]
    fun r => [r.life 0 == 22, r.life 1 == 18, yard r "Opt" == 1],
  p "Dawnhand Eulogist without an Elf" { hand := ["Dawnhand Eulogist"], library := ["Bear Cub", "Opt", "Stab"] } [.cast "Dawnhand Eulogist"] fun r => [r.life 0 == 20],
  p "Dose of Dawnglow" { field := ["Serra Angel"], hand := ["Dose of Dawnglow"], yard := ["Bear Cub"] } [.cast "Dose of Dawnglow", .pick ["Bear Cub"]]
    fun r => [onField r "Bear Cub" == 1, r.pt "Serra Angel" == some (4, 4)],
  p "Dose of Dawnglow on another turn" { field := ["Serra Angel"], hand := ["Dose of Dawnglow"], yard := ["Bear Cub"] }
    (theirMain ++ [.cast "Dose of Dawnglow", .pick ["Bear Cub"], .pick ["Serra Angel"]]) fun r => [onField r "Bear Cub" == 1, r.pt "Serra Angel" == some (2, 2)],
  p "Dream Seizer" { field := ["Serra Angel"], hand := ["Dream Seizer"], theirHand := ["Opt"] } [.cast "Dream Seizer", .yes, .pick ["Serra Angel"]]
    fun r => [yard r "Opt" == 1, r.pt "Serra Angel" == some (3, 3)],
  p "Gloom Ripper" { field := ["Scarblade Scout"], hand := ["Gloom Ripper"], yard := ["Iron-Shield Elf"], theirs := ["Serra Angel"] }
    [.cast "Gloom Ripper", .pick ["Scarblade Scout"], .pick ["Serra Angel"]] fun r => [r.pt "Scarblade Scout" == some (5, 2), r.pt "Serra Angel" == some (4, 1)],
  p "Gnarlbark Elm" { hand := ["Gnarlbark Elm"], theirs := ["Serra Angel"] } [.cast "Gnarlbark Elm", .resolve, .use "Gnarlbark Elm", .pick ["Serra Angel"]]
    fun r => [r.pt "Gnarlbark Elm" == some (3, 4), r.pt "Serra Angel" == some (2, 2)],
  p "Graveshifter" { hand := ["Graveshifter"], yard := ["Bear Cub"] } [.cast "Graveshifter", .pick ["Bear Cub"], .yes] fun r => [inHand r "Bear Cub" == 1],
  p "Grub, Storied Matriarch" { hand := ["Grub, Storied Matriarch"], yard := ["Swab Goblin", "Bear Cub", "Boggart Mischief"] }
    [.cast "Grub, Storied Matriarch", .pick ["Boggart Mischief"]] fun r => [inHand r "Boggart Mischief" == 1],
  p "Grub, Notorious Auntie" { field := ["Grub, Storied Matriarch", "Serra Angel"] } [.attack ["Grub, Notorious Auntie"], .yes, .pick ["Serra Angel"], .wait .endCombat]
    (fun r => [r.life 1 == 14, onField r "Serra Angel" == 2, r.count .battlefield "Serra Angel" == 2]) (fix := turned "Grub, Storied Matriarch"),
  p "Grub, Notorious Auntie, at the end" { field := ["Grub, Storied Matriarch", "Serra Angel"] } [.attack ["Grub, Notorious Auntie"], .yes, .pick ["Serra Angel"], .wait .endStep, .wait .upkeep]
    (fun r => [onField r "Serra Angel" == 1, r.pt "Serra Angel" == some (3, 3)]) (fix := turned "Grub, Storied Matriarch"),
  p "Gutsplitter Gang, no blight" { field := ["Gutsplitter Gang"] } (nextMain ++ [.no]) fun r => [r.life 0 == 17],
  p "Gutsplitter Gang, blight" { field := ["Gutsplitter Gang"] } (nextMain ++ [.yes]) fun r => [r.life 0 == 20, r.pt "Gutsplitter Gang" == some (4, 4)],
  p "Heirloom Auntie" { field := ["Heirloom Auntie", "Bear Cub"], hand := ["Hero's Downfall"], library := ["Opt"] } [.cast "Hero's Downfall", .pick ["Bear Cub"], .pick ["Opt"]]
    (fun r => [yard r "Opt" == 1, r.pt "Heirloom Auntie" == some (3, 3)]) (fix := withCounters "Heirloom Auntie" .m1m1 2),
  p "Iron-Shield Elf" { field := ["Iron-Shield Elf"], hand := ["Opt"] } [.use "Iron-Shield Elf"]
    fun r => [r.has "Iron-Shield Elf" .indestructible, r.tapped "Iron-Shield Elf", yard r "Opt" == 1],
  p "Moonglove Extractor" { field := ["Moonglove Extractor"] } [.attack ["Moonglove Extractor"], .wait .endCombat] fun r => [r.life 0 == 19, r.handSize 0 == 1],
  p "Moonshadow" { field := ["Moonshadow"], hand := ["Scarblade Scout"], library := ["Bear Cub", "Forest"] } [.cast "Scarblade Scout"]
    (fun r => [yard r "Forest" == 1, r.pt "Moonshadow" == some (2, 2)]) (fix := withCounters "Moonshadow" .m1m1 6),
  p "Moonshadow and other cards" { field := ["Moonshadow"], hand := ["Opt"], theirs := ["Bear Cub"] } [.cast "Opt"]
    (fun r => [r.pt "Moonshadow" == some (1, 1)]) (fix := withCounters "Moonshadow" .m1m1 6),
  p "Mornsong Aria" { field := ["Mornsong Aria"], library := ["Bear Cub", "Opt"] } [.wait .endStep, .wait .upkeep true, .pick ["Opt"], .wait .main1]
    fun r => [r.life 0 == 17, r.life 1 == 17, inHand r "Opt" == 1, r.handSize 0 == 1, r.handSize 1 == 1],
  p "Mornsong Aria and life" { field := ["Mornsong Aria"], hand := ["Moment of Triumph", "Opt"], theirs := ["Bear Cub"] } [.cast "Moment of Triumph", .pick ["Bear Cub"], .resolve, .cast "Opt"]
    fun r => [r.life 0 == 20, r.handSize 0 == 0],
  p "Mudbutton Cursetosser" { hand := ["Mudbutton Cursetosser", "Swab Goblin", "Hero's Downfall"], theirs := ["Savannah Lions", "Serra Angel"] }
    [.cast "Mudbutton Cursetosser", .pick ["mode 0"], .pick ["Swab Goblin"], .resolve, .cast "Hero's Downfall", .pick ["Mudbutton Cursetosser"], .pick ["Savannah Lions"]]
    fun r => [yard r "Savannah Lions" == 1, inHand r "Swab Goblin" == 1],
  p "Nameless Inversion" { hand := ["Glamer Gifter", "Nameless Inversion"], theirs := ["Serra Angel"] }
    [.cast "Glamer Gifter", .pick ["Serra Angel"], .resolve, .cast "Nameless Inversion", .pick ["Serra Angel"]]
    fun r => [r.pt "Serra Angel" == some (7, 1), !hasType r "Serra Angel" .angel, !hasType r "Serra Angel" .goblin],
  p "Nightmare Sower" { field := ["Nightmare Sower"], hand := ["Opt"], theirs := ["Serra Angel"] } (theirMain ++ [.cast "Opt", .pick ["Serra Angel"]]) fun r => [r.pt "Serra Angel" == some (3, 3)],
  p "Perfect Intimidation" { hand := ["Perfect Intimidation"], theirs := ["Serra Angel"], theirHand := ["Opt", "Stab", "Bear Cub"] }
    [.cast "Perfect Intimidation", .pick ["mode 0", "mode 1"], .pick ["player 1"], .pick ["Serra Angel"]]
    (fun r => [exiled r "Opt" == 1, exiled r "Stab" == 1, r.handSize 1 == 1, r.pt "Serra Angel" == some (4, 4)]) [.pick ["Opt", "Stab"]]
    (withCounters "Serra Angel" .p1p1 2),
  p "Requiting Hex" { field := ["Serra Angel"], hand := ["Requiting Hex"], theirs := ["Bear Cub"] } [.cast "Requiting Hex", .yes, .pick ["Bear Cub"]]
    fun r => [yard r "Bear Cub" == 1, r.life 0 == 22, r.pt "Serra Angel" == some (3, 3)],
  p "Requiting Hex without blight" { field := ["Serra Angel"], hand := ["Requiting Hex"], theirs := ["Bear Cub"] } [.cast "Requiting Hex", .no, .pick ["Bear Cub"]]
    fun r => [yard r "Bear Cub" == 1, r.life 0 == 20],
  p "Retched Wretch" { field := ["Retched Wretch"], hand := ["Hero's Downfall"] } [.cast "Hero's Downfall", .pick ["Retched Wretch"]]
    (fun r => [r.pt "Retched Wretch" == some (4, 2), (r.named .battlefield "Retched Wretch").all fun o => (r.game.env.chars o).abilities.isEmpty])
    (fix := withCounters "Retched Wretch" .m1m1 1),
  p "Retched Wretch without a counter" { field := ["Retched Wretch"], hand := ["Hero's Downfall"] } [.cast "Hero's Downfall", .pick ["Retched Wretch"]] fun r => [yard r "Retched Wretch" == 1],
  p "Scarblade Scout" { hand := ["Scarblade Scout"], library := ["Opt", "Stab"] } [.cast "Scarblade Scout"] fun r => [yard r "Opt" == 1, yard r "Stab" == 1],
  p "Scarblade's Malice" { field := ["Bear Cub"], hand := ["Scarblade's Malice", "Hero's Downfall"] }
    [.cast "Scarblade's Malice", .pick ["Bear Cub"], .resolve, .cast "Hero's Downfall", .pick ["Bear Cub"]] fun r => [r.pt "Elf" == some (2, 2)],
  p "Shimmercreep" { field := ["Bear Cub", "Serra Angel"], hand := ["Shimmercreep"] } [.cast "Shimmercreep"] fun r => [r.life 0 == 23, r.life 1 == 17],
  p "Taster of Wares" { field := ["Swab Goblin"], hand := ["Taster of Wares"], theirHand := ["Opt", "Stab", "Bear Cub"] }
    [.cast "Taster of Wares", .pick ["player 1"], .pick ["Opt"], .resolve, .cast "Opt"] (fun r => [r.count .graveyard "Opt" (some 1) == 1, r.handSize 0 == 1, r.handSize 1 == 2])
    [.pick ["Opt", "Bear Cub"]],
  { p "Taster of Wares leaves" { field := ["Swab Goblin"], hand := ["Taster of Wares", "Hero's Downfall"], theirHand := ["Opt", "Stab", "Bear Cub"] }
      [.cast "Taster of Wares", .pick ["player 1"], .pick ["Opt"], .resolve, .cast "Hero's Downfall", .pick ["Taster of Wares"], .resolve, .cast "Opt"]
      (fun r => [exiled r "Opt" == 1, yard r "Taster of Wares" == 1]) [.pick ["Opt", "Bear Cub"]] with unfinished := true },
  p "Twilight Diviner" { field := ["Twilight Diviner"], hand := ["Dose of Dawnglow", "Dose of Dawnglow"], yard := ["Bear Cub", "Savannah Lions"] }
    [.cast "Dose of Dawnglow", .pick ["Bear Cub"], .resolve, .cast "Dose of Dawnglow", .pick ["Savannah Lions"]] fun r => [onField r "Bear Cub" == 2, onField r "Savannah Lions" == 1],
  p "Twilight Diviner and a creature from hand" { field := ["Twilight Diviner"], hand := ["Bear Cub"] } [.cast "Bear Cub"] fun r => [onField r "Bear Cub" == 1],
  p "Unbury one" { hand := ["Unbury"], yard := ["Bear Cub", "Serra Angel"] } [.cast "Unbury", .pick ["Bear Cub"]] fun r => [inHand r "Bear Cub" == 1, r.handSize 0 == 1],
  p "Unbury two" { hand := ["Unbury"], yard := ["Swab Goblin", "Serra Angel", "Bile-Vial Boggart", "Bear Cub"] } [.cast "Unbury", .pick ["mode 1"], .pick ["Swab Goblin"], .pick ["Bile-Vial Boggart"]]
    fun r => [inHand r "Swab Goblin" == 1, inHand r "Bile-Vial Boggart" == 1, r.handSize 0 == 2] ]

end MTG.Test
