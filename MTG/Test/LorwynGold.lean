import MTG.Test.LorwynGreen

/-! # Scenarios for Lorwyn Eclipsed: multicolored cards, artifacts and lands -/

namespace MTG.Test
open MTG.Cards

/-- How much damage is marked on the permanents with this name. -/
def damageOn (r : Result) (n : String) : List Nat := (r.named .battlefield n).map fun o => (r.game.obj o).damage

/-- A field whose lands make just these colors. -/
def only (ls : List String) (n : Nat := 4) : List String := ls.flatMap (List.replicate n)

def lorwynGold : List Test := [
  p "Abigale, Eloquent First-Year" { hand := ["Abigale, Eloquent First-Year"], theirs := ["Dawn's Light Archer"] } [.cast "Abigale, Eloquent First-Year", .pick ["Dawn's Light Archer"]]
    fun r => [!r.has "Dawn's Light Archer" .reach, r.has "Dawn's Light Archer" .flying, r.has "Dawn's Light Archer" .firstStrike, r.has "Dawn's Light Archer" .lifelink],
  p "Ashling's Command, copy and damage" { field := ["Flamekin Gildweaver"], hand := ["Ashling's Command"], theirs := ["Bear Cub", "Serra Angel"] }
    [.cast "Ashling's Command", .pick ["mode 0", "mode 2"], .pick ["Flamekin Gildweaver"], .pick ["player 1"]] fun r => [onField r "Flamekin Gildweaver" == 2, onField r "Treasure" == 1, yard r "Bear Cub" == 1, damageOn r "Serra Angel" == [2]],
  p "Ashling's Command, cards and Treasures" { hand := ["Ashling's Command"] } [.cast "Ashling's Command", .pick ["mode 1", "mode 3"], .pick ["player 0"], .pick ["player 1"]]
    fun r => [r.handSize 0 == 2, r.count .battlefield "Treasure" (some 1) == 2],
  p "Boggart Cursecrafter" { field := ["Boggart Cursecrafter", "Swab Goblin"], hand := ["Hero's Downfall"] } [.cast "Hero's Downfall", .pick ["Swab Goblin"]] fun r => [r.life 1 == 19],
  p "Bre of Clan Stoutarm" { field := ["Bre of Clan Stoutarm", "Bear Cub"], library := ["Forest", "Savannah Lions", "Opt"] } [.use "Bre of Clan Stoutarm", .pick ["Bear Cub"], .resolve, .attack ["Bear Cub"], .wait .endStep, .pick ["Savannah Lions"], .wait .upkeep]
    fun r => [r.life 0 == 22, onField r "Savannah Lions" == 1, exiled r "Forest" == 1, inLibrary r "Opt" == 1],
  p "Bre and a card that's too expensive" { field := ["Bre of Clan Stoutarm", "Bear Cub"], library := ["Forest", "Serra Angel", "Opt"] } [.use "Bre of Clan Stoutarm", .pick ["Bear Cub"], .resolve, .attack ["Bear Cub"], .wait .endStep, .wait .upkeep]
    fun r => [inHand r "Serra Angel" == 1, exiled r "Forest" == 1],
  p "Bre without life gain" { field := ["Bre of Clan Stoutarm"], library := ["Savannah Lions"] } [.wait .endStep, .wait .upkeep] fun r => [inLibrary r "Savannah Lions" == 1],
  p "Brigid's Command, fight" { field := ["Bear Cub"], hand := ["Brigid's Command"], theirs := ["Serra Angel"] }
    [.cast "Brigid's Command", .pick ["mode 2", "mode 3"], .pick ["Bear Cub"], .pick ["Bear Cub"], .pick ["Serra Angel"]] fun r => [yard r "Serra Angel" == 1, damageOn r "Bear Cub" == [4]],
  p "Brigid's Command, tokens" { field := ["Goldmeadow Nomad"], hand := ["Brigid's Command"] } [.cast "Brigid's Command", .pick ["mode 0", "mode 1"], .pick ["Goldmeadow Nomad"], .pick ["player 1"]]
    fun r => [onField r "Goldmeadow Nomad" == 2, r.count .battlefield "Kithkin" (some 1) == 1],
  p "Catharsis with white mana" { field := only ["Plains"] 6, hand := ["Catharsis"], noLands := true } [.cast "Catharsis"] fun r => [onField r "Kithkin" == 2, r.pt "Kithkin" == some (1, 1)],
  p "Catharsis with red mana" { field := only ["Mountain"] 6 ++ ["Bear Cub"], hand := ["Catharsis"], noLands := true } [.cast "Catharsis"] fun r => [onField r "Kithkin" == 0, r.pt "Bear Cub" == some (3, 3), r.has "Bear Cub" .haste],
  p "Catharsis with both" { field := only ["Mountain", "Plains"] 3, hand := ["Catharsis"], noLands := true } [.cast "Catharsis"] fun r => [onField r "Kithkin" == 2, r.pt "Catharsis" == some (4, 5)],
  p "Catharsis evoked" { field := only ["Plains"] 2, hand := ["Catharsis"], noLands := true } [.cast "Catharsis" 1] fun r => [onField r "Kithkin" == 2, yard r "Catharsis" == 1],
  p "Chaos Spewer, paid" { hand := ["Chaos Spewer"] } [.cast "Chaos Spewer", .yes] fun r => [tappedLands r == 5, r.pt "Chaos Spewer" == some (5, 4)],
  p "Chaos Spewer, blight" { hand := ["Chaos Spewer"] } [.cast "Chaos Spewer", .no] fun r => [tappedLands r == 3, r.pt "Chaos Spewer" == some (3, 2)],
  p "Chitinous Graspling" { field := ["Chitinous Graspling"] } [.resolve] fun r => [r.has "Chitinous Graspling" .reach, hasType r "Chitinous Graspling" .giant],
  p "Deceit with blue mana" { field := only ["Island"] 6, hand := ["Deceit"], noLands := true, theirs := ["Phyrexian Arena"], theirHand := ["Opt"] } [.cast "Deceit", .pick ["Phyrexian Arena"]] fun r => [inHand r "Phyrexian Arena" 1 == 1, inHand r "Opt" 1 == 1],
  p "Deceit evoked with black mana" { field := only ["Swamp"] 2, hand := ["Deceit"], noLands := true, theirHand := ["Forest", "Opt"] } [.cast "Deceit" 1] fun r => [yard r "Opt" == 1, inHand r "Forest" 1 == 1, yard r "Deceit" == 1],
  p "Deepchannel Duelist" { field := ["Deepchannel Duelist", "Adept Watershaper"] } [.attack ["Adept Watershaper"], .wait .endStep, .pick ["Adept Watershaper"], .wait .upkeep]
    fun r => [r.pt "Adept Watershaper" == some (4, 5), !r.tapped "Adept Watershaper", r.pt "Deepchannel Duelist" == some (2, 2)],
  p "Deepway Navigator" { field := ["Silvergill Peddler", "Gravelgill Scoundrel", "Adept Watershaper", "Bear Cub"], hand := ["Deepway Navigator"] }
    [.attack ["Silvergill Peddler", "Gravelgill Scoundrel", "Adept Watershaper", "Bear Cub"], .no, .wait .declareAttackers, .cast "Deepway Navigator", .resolve, .wait .endCombat]
    fun r => [r.life 1 == 9, !r.tapped "Silvergill Peddler", r.tapped "Bear Cub"],
  p "Doran, Besieged by Time" { field := ["Doran, Besieged by Time"], hand := ["Great Forest Druid"] } [.cast "Great Forest Druid", .resolve, .attack ["Doran, Besieged by Time"], .wait .endCombat]
    fun r => [tappedLands r == 1, r.life 1 == 15, r.pt "Doran, Besieged by Time" == some (5, 10)],
  p "Doran and a blocker" { field := ["Doran, Besieged by Time", "Lys Alana Informant"], theirs := ["Bear Cub"] } [.wait .endStep, .wait .declareAttackers, .block [("Lys Alana Informant", "Bear Cub")], .wait .endCombat]
    (fun r => [yard r "Bear Cub" == 1, r.pt "Lys Alana Informant" == some (5, 3)]) [.wait .main1 true, .attack ["Bear Cub"]],
  p "Dream Harvest" { hand := ["Dream Harvest"], theirLibrary := ["Forest", "Bear Cub", "Savannah Lions", "Serra Angel", "Opt"] } [.cast "Dream Harvest", .resolve, .cast "Serra Angel", .resolve, .cast "Bear Cub"]
    fun r => [onField r "Serra Angel" == 1, onField r "Bear Cub" == 1, exiled r "Savannah Lions" == 1, exiled r "Forest" == 1, inLibrary r "Opt" == 1, tappedLands r == 7],
  p "Eclipsed Boggart" { hand := ["Eclipsed Boggart"], library := ["Forest", "Mountain", "Bear Cub", "Swab Goblin"] } [.cast "Eclipsed Boggart", .pick ["Swab Goblin"]] fun r => [inHand r "Swab Goblin" == 1, inLibrary r "Mountain" == 1],
  p "Eclipsed Elf" { hand := ["Eclipsed Elf"], library := ["Forest", "Mountain", "Bear Cub", "Swab Goblin"] } [.cast "Eclipsed Elf", .pick ["Forest"]] fun r => [inHand r "Forest" == 1],
  p "Eclipsed Flamekin" { hand := ["Eclipsed Flamekin"], library := ["Forest", "Blood Crypt", "Bear Cub", "Swab Goblin"] } [.cast "Eclipsed Flamekin", .pick ["Blood Crypt"]] fun r => [inHand r "Blood Crypt" == 1],
  p "Eclipsed Kithkin" { hand := ["Eclipsed Kithkin"], library := ["Bear Cub", "Mountain", "Brigid's Command", "Swab Goblin"] } [.cast "Eclipsed Kithkin", .pick ["Brigid's Command"]] fun r => [inHand r "Brigid's Command" == 1],
  p "Eclipsed Merrow" { hand := ["Eclipsed Merrow"], library := ["Forest", "Mountain", "Bear Cub", "Swab Goblin"] } [.cast "Eclipsed Merrow"] fun r => [r.handSize 0 == 0, inLibrary r "Bear Cub" == 1],
  p "Emptiness with white mana" { field := only ["Plains"] 6, hand := ["Emptiness"], yard := ["Bear Cub", "Serra Angel"], noLands := true } [.cast "Emptiness"] fun r => [onField r "Bear Cub" == 1, yard r "Serra Angel" == 1],
  p "Emptiness with black mana" { field := only ["Swamp"] 6, hand := ["Emptiness"], yard := ["Bear Cub"], noLands := true, theirs := ["Serra Angel"] } [.cast "Emptiness", .pick ["Serra Angel"]] fun r => [r.pt "Serra Angel" == some (1, 1), yard r "Bear Cub" == 1],
  p "Feisty Spikeling" { field := ["Feisty Spikeling"] } [.resolve] fun r => [r.has "Feisty Spikeling" .firstStrike],
  p "Feisty Spikeling on another turn" { field := ["Feisty Spikeling"] } [.wait .endStep, .wait .upkeep] fun r => [!r.has "Feisty Spikeling" .firstStrike],
  p "Figure of Fable" { field := ["Figure of Fable"] ++ only ["Forest"] 10, noLands := true, theirHand := ["Opt"] } [.use "Figure of Fable" 0, .resolve, .use "Figure of Fable" 1, .resolve, .use "Figure of Fable" 2]
    fun r => [r.pt "Figure of Fable" == some (7, 8), hasType r "Figure of Fable" .avatar, hasType r "Figure of Fable" .kithkin, !hasType r "Figure of Fable" .soldier, r.has "Figure of Fable" .protection],
  p "Figure of Fable, too early" { field := ["Figure of Fable"] } [.use "Figure of Fable" 1] fun r => [r.pt "Figure of Fable" == some (1, 1)],
  p "Figure of Fable's protection" { field := ["Figure of Fable"] ++ only ["Forest"] 11, noLands := true, theirs := ["Serra Angel"], hand := ["Blossoming Defense"] }
    [.use "Figure of Fable" 0, .resolve, .use "Figure of Fable" 1, .resolve, .use "Figure of Fable" 2, .resolve, .cast "Blossoming Defense", .pick ["Figure of Fable"]]
    fun r => [!canBlock r "Serra Angel" "Figure of Fable", r.pt "Figure of Fable" == some (9, 10)],
  p "Flaring Cinder" { hand := ["Flaring Cinder", "Opt", "Serra Angel", "Stab"] } [.cast "Flaring Cinder", .yes, .pick ["Opt"], .resolve, .cast "Serra Angel", .yes, .pick ["Stab"]] fun r => [yard r "Opt" == 1, yard r "Stab" == 1],
  p "Gangly Stompling" { field := ["Gangly Stompling"] } [.resolve] fun r => [r.has "Gangly Stompling" .trample],
  p "Glister Bairn" { field := ["Glister Bairn", "Serra Angel"] } [.wait .beginCombat, .pick ["Serra Angel"], .resolve, .wait .declareAttackers] fun r => [r.pt "Serra Angel" == some (7, 7)],
  p "Grub's Command, haste and removal" { field := ["Swab Goblin"], hand := ["Grub's Command"], theirs := ["Serra Angel"] } [.cast "Grub's Command", .pick ["mode 1", "mode 2"], .pick ["player 0"], .pick ["Serra Angel"]]
    fun r => [r.pt "Swab Goblin" == some (3, 3), yard r "Serra Angel" == 1],
  p "Grub's Command, copy and mill" { field := ["Swab Goblin"], hand := ["Grub's Command"], library := ["Opt", "Bile-Vial Boggart", "Bear Cub", "Boggart Mischief", "Forest"] }
    [.cast "Grub's Command", .pick ["mode 0", "mode 3"], .pick ["Swab Goblin"], .pick ["player 0"]] fun r => [onField r "Swab Goblin" == 2, inHand r "Bile-Vial Boggart" == 1, inHand r "Boggart Mischief" == 1, yard r "Bear Cub" == 1],
  p "High Perfect Morcant" { hand := ["High Perfect Morcant", "Scarblade Scout"], theirs := ["Serra Angel"] } [.cast "High Perfect Morcant", .resolve, .cast "Scarblade Scout"] fun r => [r.pt "Serra Angel" == some (2, 2)],
  p "High Perfect Morcant proliferates" { field := ["High Perfect Morcant", "Scarblade Scout", "Iron-Shield Elf"], theirs := ["Serra Angel"] } [.use "High Perfect Morcant", .pick ["Serra Angel"]]
    (fun r => [r.pt "Serra Angel" == some (2, 2), r.tapped "High Perfect Morcant"]) (fix := withCounters "Serra Angel" .m1m1 1),
  p "Hovel Hurler" { field := ["Bear Cub"], hand := ["Hovel Hurler"] } [.cast "Hovel Hurler", .resolve, .use "Hovel Hurler", .pick ["Bear Cub"]] fun r => [r.pt "Hovel Hurler" == some (5, 6), r.pt "Bear Cub" == some (3, 2), r.has "Bear Cub" .flying],
  p "Kirol, Attentive First-Year" { field := ["Kirol, Attentive First-Year", "Bear Cub"], hand := ["Elder Auntie"] } [.cast "Elder Auntie", .use "Kirol, Attentive First-Year", .pick ["Kirol, Attentive First-Year", "Bear Cub"]]
    fun r => [onField r "Goblin" == 2, r.tapped "Bear Cub"],
  p "Lluwen, Imperfect Naturalist" { hand := ["Lluwen, Imperfect Naturalist"], library := ["Opt", "Bear Cub", "Forest", "Stab"] } [.cast "Lluwen, Imperfect Naturalist", .pick ["Opt", "Bear Cub", "Forest", "Stab"], .yes, .pick ["Bear Cub"]]
    fun r => [onTop r 1 == ["Bear Cub"], yard r "Forest" == 1],
  p "Lluwen makes Worms" { field := ["Lluwen, Imperfect Naturalist"], hand := ["Forest"], yard := ["Swamp", "Opt"] } [.use "Lluwen, Imperfect Naturalist"] fun r => [onField r "Worm" == 2],
  { p "Maralen, Fae Ascendant" { hand := ["Maralen, Fae Ascendant", "Glamermite"], theirLibrary := ["Opt", "Serra Angel", "Savannah Lions", "Bear Cub"] }
    [.cast "Maralen, Fae Ascendant", .resolve, .cast "Opt", .resolve, .cast "Glamermite", .resolve, .cast "Bear Cub"]
    fun r => [r.count .graveyard "Opt" (some 1) == 1, exiled r "Bear Cub" == 1, exiled r "Savannah Lions" == 1, exiled r "Serra Angel" == 1]
    with unfinished := true },
  p "Maralen and a card with mana value 2" { field := ["Maralen, Fae Ascendant"], hand := ["Glamermite"], theirLibrary := ["Bear Cub", "Serra Angel"] } [.cast "Glamermite", .resolve, .cast "Bear Cub"]
    fun r => [onField r "Bear Cub" == 1, exiled r "Serra Angel" == 1],
  { p "Maralen's limit" { field := ["Maralen, Fae Ascendant"], hand := ["Glamermite"], theirLibrary := ["Bear Cub", "Serra Angel"] } [.cast "Glamermite", .resolve, .cast "Serra Angel"]
      fun r => [exiled r "Bear Cub" == 1, exiled r "Serra Angel" == 1] with unfinished := true },
  p "Merrow Skyswimmer" { field := ["Bear Cub", "Serra Angel"], hand := ["Merrow Skyswimmer"] } [.cast "Merrow Skyswimmer", .pick ["Bear Cub", "Serra Angel"]] fun r => [onField r "Merfolk" == 1, r.tapped "Bear Cub"],
  p "Mischievous Sneakling" { hand := ["Mischievous Sneakling"] } (theirMain ++ [.cast "Mischievous Sneakling"]) fun r => [onField r "Mischievous Sneakling" == 1, r.game.turn == 6],
  p "Morcant's Loyalist" { field := ["Morcant's Loyalist", "Scarblade Scout"], hand := ["Hero's Downfall"], yard := ["Iron-Shield Elf"] } [.cast "Hero's Downfall", .pick ["Morcant's Loyalist"]]
    fun r => [inHand r "Iron-Shield Elf" == 1, r.pt "Scarblade Scout" == some (2, 2)],
  p "Morcant's Loyalist can't return itself" { field := ["Morcant's Loyalist"], hand := ["Hero's Downfall"] } [.cast "Hero's Downfall", .pick ["Morcant's Loyalist"]] fun r => [yard r "Morcant's Loyalist" == 1],
  p "Noggle Robber" { hand := ["Noggle Robber", "Hero's Downfall"] } [.cast "Noggle Robber", .resolve, .cast "Hero's Downfall", .pick ["Noggle Robber"]] fun r => [onField r "Treasure" == 2],
  p "Prideful Feastling" { field := ["Prideful Feastling"] } [.attack ["Prideful Feastling"], .wait .endCombat] fun r => [r.life 0 == 22],
  p "Raiding Schemes" { field := ["Raiding Schemes", "Swab Goblin", "Elder Auntie"], hand := ["Sear"], theirs := ["Serra Angel", "Shivan Dragon"] }
    [.cast "Sear", .yes, .pick ["Serra Angel"], .pick ["Swab Goblin", "Elder Auntie"], .pick ["Shivan Dragon"]] fun r => [yard r "Serra Angel" == 1, damageOn r "Shivan Dragon" == [4], r.tapped "Swab Goblin"],
  p "Reaping Willow" { hand := ["Reaping Willow"], yard := ["Bear Cub", "Serra Angel"] } [.cast "Reaping Willow", .resolve, .use "Reaping Willow", .pick ["Bear Cub"]] fun r => [onField r "Bear Cub" == 1, r.pt "Reaping Willow" == some (3, 6)],
  p "Sanar, Innovative First-Year" { field := ["Sanar, Innovative First-Year"], library := ["Forest", "Swamp", "Tweeze", "Opt", "Bear Cub"] }
    (nextMain ++ [.pick ["Opt"], .pick ["Tweeze"], .resolve, .cast "Tweeze", .pick ["player 1"]]) fun r => [r.life 1 == 17, exiled r "Opt" == 1, inLibrary r "Bear Cub" == 1, inLibrary r "Swamp" == 1],
  p "Shadow Urchin" { field := ["Shadow Urchin", "Bear Cub"], hand := ["Hero's Downfall"], library := ["Forest", "Opt"] } [.cast "Hero's Downfall", .pick ["Bear Cub"], .resolve, .play "Forest"]
    (fun r => [landCount r == 16, exiled r "Opt" == 1]) (fix := withCounters "Bear Cub" .p1p1 2),
  p "Shadow Urchin attacks" { field := ["Shadow Urchin", "Bear Cub"] } [.attack ["Shadow Urchin"], .pick ["Bear Cub"], .wait .endCombat] fun r => [r.pt "Bear Cub" == some (1, 1), r.life 1 == 17],
  p "Stoic Grove-Guide" { yard := ["Stoic Grove-Guide"] } [.use "Stoic Grove-Guide"] fun r => [onField r "Elf" == 1, exiled r "Stoic Grove-Guide" == 1],
  p "Sygg's Command, copy and stun" { field := ["Adept Watershaper"], hand := ["Sygg's Command"], theirs := ["Serra Angel"] } [.cast "Sygg's Command", .pick ["mode 0", "mode 3"], .pick ["Adept Watershaper"], .pick ["Serra Angel"]]
    fun r => [onField r "Adept Watershaper" == 2, r.tapped "Serra Angel", r.counters "Serra Angel" .stun == 1],
  p "Sygg's Command, lifelink and a card" { field := ["Bear Cub"], hand := ["Sygg's Command"] } [.cast "Sygg's Command", .pick ["mode 1", "mode 2"], .pick ["player 0"], .pick ["player 0"]] fun r => [r.has "Bear Cub" .lifelink, r.handSize 0 == 1],
  p "Tam, Mindful First-Year" { field := ["Tam, Mindful First-Year", "Bear Cub"], theirHand := ["Hero's Downfall"] } [.use "Tam, Mindful First-Year", .pick ["Bear Cub"]]
    (fun r => [r.has "Bear Cub" .hexproof, (r.named .battlefield "Bear Cub").all fun o => (r.game.env.chars o).colors.length == 5]),
  p "Tam and removal of another color" { field := ["Tam, Mindful First-Year", "Bear Cub"], theirHand := ["Hero's Downfall"] } [.wait .endStep, .wait .upkeep, .wait .main2] (fun r => [yard r "Bear Cub" == 1]) [.wait .main1 true, .cast "Hero's Downfall", .pick ["Bear Cub"]],
  { p "Tam and removal of the same color" { field := ["Tam, Mindful First-Year", "Swab Goblin"], theirHand := ["Sear"] } [.wait .endStep, .wait .upkeep, .wait .main2] (fun r => [onField r "Swab Goblin" == 1]) [.wait .main1 true, .cast "Sear", .pick ["Swab Goblin"]]
    with unfinished := true },
  p "Thoughtweft Lieutenant" { field := ["Bear Cub"], hand := ["Thoughtweft Lieutenant", "Goldmeadow Nomad"] } [.cast "Thoughtweft Lieutenant", .pick ["Bear Cub"], .resolve, .cast "Goldmeadow Nomad", .pick ["Bear Cub"]] fun r => [r.pt "Bear Cub" == some (4, 4), r.has "Bear Cub" .trample],
  p "Trystan's Command, return and pump" { field := ["Bear Cub"], hand := ["Trystan's Command"], yard := ["Forest", "Serra Angel", "Opt"] } [.cast "Trystan's Command", .pick ["mode 1", "mode 3"], .pick ["Forest", "Serra Angel"], .pick ["player 0"]]
    (fun r => [inHand r "Forest" == 1, inHand r "Serra Angel" == 1, r.pt "Bear Cub" == some (5, 5), !r.tapped "Bear Cub"]) (fix := tappedAtFirst "Bear Cub"),
  p "Trystan's Command, copy and destroy" { field := ["Scarblade Scout"], hand := ["Trystan's Command"], theirs := ["Phyrexian Arena"] } [.cast "Trystan's Command", .pick ["mode 0", "mode 2"], .pick ["Scarblade Scout"], .pick ["Phyrexian Arena"]]
    fun r => [onField r "Scarblade Scout" == 2, yard r "Phyrexian Arena" == 1],
  p "Twinflame Travelers" { field := ["Twinflame Travelers"], hand := ["Flamekin Gildweaver", "Elder Auntie"] } [.cast "Flamekin Gildweaver", .resolve, .cast "Elder Auntie"] fun r => [onField r "Treasure" == 2, onField r "Goblin" == 1],
  p "Vibrance with red mana" { field := only ["Mountain"] 5, hand := ["Vibrance"], noLands := true } [.cast "Vibrance", .pick ["player 1"]] fun r => [r.life 1 == 17, r.life 0 == 20],
  p "Vibrance evoked with green mana" { field := only ["Forest"] 2, hand := ["Vibrance"], library := ["Opt", "Steam Vents"], noLands := true } [.cast "Vibrance" 1, .pick [], .pick ["Steam Vents"]] fun r => [r.life 0 == 22, inHand r "Steam Vents" == 1, yard r "Vibrance" == 1],
  p "Voracious Tome-Skimmer" { field := ["Voracious Tome-Skimmer"], hand := ["Aquitect's Defenses"] } (theirMain ++ [.cast "Aquitect's Defenses", .pick ["Voracious Tome-Skimmer"], .yes]) fun r => [r.life 0 == 19, r.handSize 0 == 1],
  p "Wary Farmer" { field := ["Wary Farmer"], hand := ["Bear Cub"], library := ["Opt"] } [.cast "Bear Cub", .wait .endStep, .pick ["Opt"], .wait .upkeep] fun r => [yard r "Opt" == 1],
  p "Wary Farmer without another creature" { field := ["Wary Farmer"], library := ["Opt"] } [.wait .endStep, .wait .upkeep] fun r => [onTop r 1 == ["Opt"]],
  p "Wistfulness with both" { field := only ["Forest", "Island"] 3, hand := ["Wistfulness", "Opt"], noLands := true, theirs := ["Phyrexian Arena"] } [.cast "Wistfulness", .pick [], .pick ["Phyrexian Arena"], .pick ["Opt"]] fun r => [exiled r "Phyrexian Arena" == 1, r.handSize 0 == 2, yard r "Opt" == 1],
  p "Chronicle of Victory" { field := ["Bear Cub"], hand := ["Chronicle of Victory", "Bear Cub", "Opt"] } [.cast "Chronicle of Victory", .pick ["Bear"], .resolve, .cast "Bear Cub"]
    fun r => [r.pt "Bear Cub" == some (4, 4), r.has "Bear Cub" .firstStrike, r.has "Bear Cub" .trample, r.handSize 0 == 2],
  p "Dawn-Blessed Pennant" { hand := ["Dawn-Blessed Pennant", "Swab Goblin"], yard := ["Boggart Mischief", "Bear Cub"] } [.cast "Dawn-Blessed Pennant", .pick ["Goblin"], .resolve, .cast "Swab Goblin", .resolve, .use "Dawn-Blessed Pennant", .pick ["Boggart Mischief"]]
    fun r => [r.life 0 == 21, inHand r "Boggart Mischief" == 1, yard r "Dawn-Blessed Pennant" == 1],
  p "Firdoch Core" { field := ["Firdoch Core"] } [.use "Firdoch Core"] fun r => [r.pt "Firdoch Core" == some (4, 4), hasType r "Firdoch Core" .elf],
  p "Foraging Wickermaw" { field := ["Foraging Wickermaw", "Forest", "Forest"], hand := ["Glamermite", "Summit Sentinel"], noLands := true } [.special "use Foraging Wickermaw", .pick ["blue"]]
    fun r => [(r.named .battlefield "Foraging Wickermaw").all fun o => (r.game.env.chars o).colors == [.blue], ((r.game.player 0).mana.map (·.type)) == [.color .blue]],
  p "Gathering Stone" { hand := ["Gathering Stone", "Swab Goblin"], library := ["Boggart Mischief", "Opt"] } [.cast "Gathering Stone", .pick ["Goblin"], .yes, .resolve, .cast "Swab Goblin"] fun r => [inHand r "Boggart Mischief" == 1, tappedLands r == 5],
  p "Gathering Stone and another card" { hand := ["Gathering Stone"], library := ["Opt"] } [.cast "Gathering Stone", .pick ["Goblin"], .yes] fun r => [yard r "Opt" == 1],
  p "Gathering Stone, a card left on top" { hand := ["Gathering Stone"], library := ["Swab Goblin"] } [.cast "Gathering Stone", .pick ["Goblin"], .no, .no] fun r => [onTop r 1 == ["Swab Goblin"]],
  p "Mirrormind Crown" { field := ["Mirrormind Crown", "Serra Angel"], hand := ["Sourbread Auntie", "Elder Auntie"] } [.use "Mirrormind Crown", .pick ["Serra Angel"], .resolve, .cast "Sourbread Auntie", .yes, .pick [], .yes, .resolve, .cast "Elder Auntie"]
    fun r => [onField r "Serra Angel" == 3, onField r "Goblin" == 1],
  p "Puca's Eye" { field := ["Savannah Lions", "Glamermite", "Swab Goblin", "Diregraf Ghoul"], hand := ["Puca's Eye"] } [.cast "Puca's Eye", .pick ["green"], .resolve, .use "Puca's Eye"] fun r => [r.handSize 0 == 2],
  { p "Puca's Eye with too few colors" { field := ["Puca's Eye"] } [.use "Puca's Eye"] fun r => [!r.tapped "Puca's Eye"] with unfinished := true },
  p "Springleaf Drum" { field := ["Springleaf Drum", "Forest", "Swab Goblin"], hand := ["Bear Cub"], noLands := true } [.cast "Bear Cub"] fun r => [onField r "Bear Cub" == 1, r.tapped "Swab Goblin"],
  p "Stalactite Dagger" { hand := ["Stalactite Dagger"], field := ["Bear Cub"] } [.cast "Stalactite Dagger", .resolve, .use "Stalactite Dagger", .pick ["Bear Cub"]] fun r => [onField r "Shapeshifter" == 1, r.pt "Bear Cub" == some (3, 3), hasType r "Bear Cub" .goblin],
  p "Blood Crypt" { hand := ["Blood Crypt"] } [.play "Blood Crypt", .yes] fun r => [r.life 0 == 18, !r.tapped "Blood Crypt"],
  p "Blood Crypt, tapped" { hand := ["Blood Crypt"] } [.play "Blood Crypt", .no] fun r => [r.life 0 == 20, r.tapped "Blood Crypt"],
  p "Hallowed Fountain" { field := ["Hallowed Fountain", "Hallowed Fountain", "Hallowed Fountain", "Hallowed Fountain"], hand := ["Deepway Navigator", "Deepchannel Duelist"], noLands := true } [.cast "Deepway Navigator", .resolve, .cast "Deepchannel Duelist"] fun r => [onField r "Deepchannel Duelist" == 1],
  p "Overgrown Tomb" { field := ["Overgrown Tomb", "Overgrown Tomb"], hand := ["Lluwen, Imperfect Naturalist"], noLands := true } [.cast "Lluwen, Imperfect Naturalist"] fun r => [onField r "Lluwen, Imperfect Naturalist" == 1],
  p "Steam Vents" { hand := ["Steam Vents"] } [.play "Steam Vents", .yes] fun r => [r.life 0 == 18, landCount r == 16],
  p "Temple Garden" { field := ["Temple Garden", "Temple Garden"], hand := ["Thoughtweft Lieutenant"], noLands := true } [.cast "Thoughtweft Lieutenant"] fun r => [onField r "Thoughtweft Lieutenant" == 1],
  p "Eclipsed Realms" { hand := ["Eclipsed Realms", "Swab Goblin"], field := ["Forest"], noLands := true } [.play "Eclipsed Realms", .pick ["Goblin"], .cast "Swab Goblin"] fun r => [onField r "Swab Goblin" == 1],
  p "Eclipsed Realms pays for its type" { hand := ["Eclipsed Realms", "Bile-Vial Boggart"], noLands := true } [.play "Eclipsed Realms", .pick ["Goblin"], .cast "Bile-Vial Boggart"] fun r => [onField r "Bile-Vial Boggart" == 1],
  p "Eclipsed Realms and another type" { hand := ["Eclipsed Realms", "Virulent Emissary"], noLands := true } [.play "Eclipsed Realms", .pick ["Goblin"], .cast "Virulent Emissary"] fun r => [inHand r "Virulent Emissary" == 1],
  p "Evolving Wilds" { field := ["Evolving Wilds"], library := ["Opt", "Island"] } [.use "Evolving Wilds", .pick ["Island"]] fun r => [landCount r == 16, yard r "Evolving Wilds" == 1] ]

end MTG.Test
