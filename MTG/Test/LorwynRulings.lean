import MTG.Test.LorwynGold

/-!
# Scenarios for Lorwyn Eclipsed: official rulings

Each card of the set already has a scenario.  These are the awkward cases that the official rulings
for the set describe: what an effect overwrites, what it still knows when an object is gone, what
happens at the same time, and what a copy copies.
-/

namespace MTG.Test
open MTG.Cards

private def types : List Test := [
  -- changeling applies before the effect that takes it away (613)
  p "Ruling: changeling without abilities" { hand := ["Abigale, Eloquent First-Year"], theirs := ["Changeling Wayfinder"] }
    [.cast "Abigale, Eloquent First-Year", .pick ["Changeling Wayfinder"]]
    fun r => [!r.has "Changeling Wayfinder" .changeling, hasType r "Changeling Wayfinder" .goblin, r.has "Changeling Wayfinder" .flying],
  p "Ruling: Noggle the Mind on a changeling" { hand := ["Noggle the Mind"], theirs := ["Rooftop Percher"] }
    [.cast "Noggle the Mind", .pick ["Rooftop Percher"]]
    fun r => [!hasType r "Rooftop Percher" .goblin, hasType r "Rooftop Percher" .noggle, r.pt "Rooftop Percher" == some (1, 1), !r.has "Rooftop Percher" .flying],
  p "Ruling: Noggle the Mind and a pump" { hand := ["Noggle the Mind", "Giant Growth"], theirs := ["Serra Angel"] }
    [.cast "Giant Growth", .pick ["Serra Angel"], .resolve, .cast "Noggle the Mind", .pick ["Serra Angel"]]
    fun r => [r.pt "Serra Angel" == some (4, 4)],
  p "Ruling: Noggle the Mind after Firdoch Core" { field := ["Firdoch Core"], hand := ["Noggle the Mind"] }
    [.use "Firdoch Core", .resolve, .cast "Noggle the Mind", .pick ["Firdoch Core"]]
    fun r => [r.pt "Firdoch Core" == some (1, 1)],
  p "Ruling: Nameless Inversion" { field := ["Swab Goblin", "Elder Auntie"], hand := ["Nameless Inversion"], theirs := ["Changeling Wayfinder", "Serra Angel"] }
    [.cast "Nameless Inversion", .pick ["Serra Angel"]]
    fun r => [!hasType r "Serra Angel" .angel, r.pt "Serra Angel" == some (7, 1)],
  p "Ruling: Goatnap a changeling" { hand := ["Goatnap"], theirs := ["Changeling Wayfinder"] }
    [.cast "Goatnap", .pick ["Changeling Wayfinder"]] fun r => [r.pt "Changeling Wayfinder" == some (4, 2)],
  p "Ruling: Figure of Fable is no longer a Scout" { field := ["Figure of Fable"] }
    [.use "Figure of Fable" 0, .resolve, .use "Figure of Fable" 1, .resolve]
    fun r => [!hasType r "Figure of Fable" .scout, hasType r "Figure of Fable" .soldier, r.pt "Figure of Fable" == some (4, 5)],
  p "Ruling: Figure of Fable goes back" { field := ["Figure of Fable"] }
    [.use "Figure of Fable" 0, .resolve, .use "Figure of Fable" 1, .resolve, .use "Figure of Fable" 0, .resolve]
    fun r => [hasType r "Figure of Fable" .scout, r.pt "Figure of Fable" == some (2, 3)],
  p "Ruling: Curious Colossus and later creatures" { field := only ["Plains"] 7, hand := ["Curious Colossus"], theirs := ["Serra Angel", "Rooftop Percher"], theirHand := ["Resolute Reinforcements"], noLands := true }
    [.cast "Curious Colossus"]
    (fun r => [r.pt "Serra Angel" == some (1, 1), !r.has "Serra Angel" .flying, hasType r "Rooftop Percher" .goblin, hasType r "Serra Angel" .angel, hasType r "Serra Angel" .coward]),
  p "Ruling: a kindred enchantment is a Goblin, not a creature" { field := ["Boggart Mischief"], hand := ["Champion of the Weird"] }
    [.cast "Champion of the Weird", .pick ["Boggart Mischief"]]
    fun r => [exiled r "Boggart Mischief" == 1, onField r "Champion of the Weird" == 1],
  p "Ruling: Celestial Reunion beholds creatures only" { field := ["Boggart Mischief", "Swab Goblin"], hand := ["Celestial Reunion"], library := ["Elder Auntie"] }
    [.cast "Celestial Reunion", .num 3, .pick ["Elder Auntie"]] fun r => [inHand r "Elder Auntie" == 1, onField r "Elder Auntie" == 0]]

private def damage : List Test := [
  p "Ruling: Adept Watershaper leaves" { field := ["Adept Watershaper", "Bear Cub"], hand := ["Unsummon"], theirs := ["Serra Angel"] }
    [.attack ["Bear Cub"], .wait .main2, .cast "Unsummon", .pick ["Adept Watershaper"]]
    (fun r => [yard r "Bear Cub" == 1]) [.block [("Serra Angel", "Bear Cub")]],
  p "Ruling: wither and Blossombind" { field := ["Bear Cub"], hand := ["Blossombind", "Barbed Bloodletter", "Assert Perfection"], theirs := ["Serra Angel"] }
    [.cast "Blossombind", .pick ["Serra Angel"], .resolve, .cast "Barbed Bloodletter", .resolve, .cast "Assert Perfection", .pick ["Bear Cub"], .pick ["Serra Angel"]]
    fun r => [r.pt "Serra Angel" == some (4, 4), damageOn r "Serra Angel" == [0], yard r "Assert Perfection" == 1],
  p "Ruling: wither from Assert Perfection" { field := ["Bear Cub"], hand := ["Barbed Bloodletter", "Assert Perfection"], theirs := ["Curious Colossus"] }
    [.cast "Barbed Bloodletter", .resolve, .cast "Assert Perfection", .pick ["Bear Cub"], .pick ["Curious Colossus"]]
    fun r => [r.pt "Curious Colossus" == some (3, 3), damageOn r "Curious Colossus" == [0]],
  p "Ruling: Assert Perfection without its first target" { field := ["Bear Cub"], hand := ["Assert Perfection"], theirs := ["Serra Angel"], theirHand := ["Stab"] }
    [.cast "Assert Perfection", .pick ["Bear Cub"], .pick ["Serra Angel"]]
    (fun r => [yard r "Bear Cub" == 1, damageOn r "Serra Angel" == [0]]) [.cast "Stab", .pick ["Bear Cub"]],
  p "Ruling: Boldwyr Aggressor leaves after first-strike damage" { field := ["Boldwyr Aggressor", "Goliath Daydreamer"], hand := ["Unsummon"] }
    [.attack ["Goliath Daydreamer"], .wait .firstStrikeDamage, .cast "Unsummon", .pick ["Boldwyr Aggressor"], .wait .main2]
    fun r => [r.life 1 == 16],
  p "Ruling: Boldwyr Aggressor stays" { field := ["Boldwyr Aggressor", "Goliath Daydreamer"] }
    [.attack ["Goliath Daydreamer"], .wait .main2] fun r => [r.life 1 == 12],
  p "Ruling: Collective Inferno and trample" { field := ["Prismabasher"], hand := ["Collective Inferno"], theirs := ["Bear Cub"] }
    [.cast "Collective Inferno", .pick ["Elemental"], .resolve, .attack ["Prismabasher"], .num 4, .wait .main2]
    (fun r => [r.life 1 == 12, yard r "Bear Cub" == 1]) [.block [("Bear Cub", "Prismabasher")]],
  p "Ruling: Feed the Flames and another death" { hand := ["Feed the Flames", "Hero's Downfall"], theirs := ["Curious Colossus"] }
    [.cast "Feed the Flames", .pick ["Curious Colossus"], .resolve, .cast "Hero's Downfall", .pick ["Curious Colossus"]]
    fun r => [exiled r "Curious Colossus" == 1, yard r "Curious Colossus" == 0],
  p "Ruling: Safewright Cavalry with menace" { field := ["Safewright Cavalry", "Battlesong Berserker"], theirs := ["Bear Cub", "Serra Angel"] }
    [.attack ["Safewright Cavalry"], .pick ["Safewright Cavalry"], .wait .main2]
    (fun r => [r.has "Safewright Cavalry" .menace, r.life 1 == 15])
    [.block [("Serra Angel", "Safewright Cavalry"), ("Bear Cub", "Safewright Cavalry")]],
  p "Ruling: Champion of the Path and an Elemental that's gone" { field := ["Champion of the Path"], hand := ["Flamekin Gildweaver"], theirHand := ["Hero's Downfall"] }
    [.cast "Flamekin Gildweaver"]
    (fun r => [r.life 1 == 16, yard r "Flamekin Gildweaver" == 1])
    [.once "Flamekin Gildweaver", .cast "Hero's Downfall", .pick ["Flamekin Gildweaver"]]]

private def together : List Test := [
  p "Ruling: Boggart Mischief and several Goblins" { field := ["Boggart Mischief", "Swab Goblin", "Elder Auntie", "Bear Cub"], hand := ["Day of Judgment"] }
    [.cast "Day of Judgment"] fun r => [r.life 0 == 22, r.life 1 == 18],
  p "Ruling: Boggart Cursecrafter dies too" { field := ["Boggart Cursecrafter", "Swab Goblin", "Elder Auntie"], hand := ["Day of Judgment"] }
    [.cast "Day of Judgment"] fun r => [r.life 1 == 18],
  p "Ruling: Reluctant Dounguard enters with others" { hand := ["Bloodline Bidding"], yard := ["Reluctant Dounguard", "Timid Shieldbearer", "Goldmeadow Nomad"] }
    [.cast "Bloodline Bidding", .pick ["Kithkin"]] fun r => [r.pt "Reluctant Dounguard" == some (4, 4), r.counters "Reluctant Dounguard" .m1m1 == 0],
  p "Ruling: High Perfect Morcant enters with another Elf" { hand := ["Bloodline Bidding"], yard := ["High Perfect Morcant", "Dawn's Light Archer"], theirs := ["Serra Angel"] }
    [.cast "Bloodline Bidding", .pick ["Elf"]]
    fun r => [onField r "High Perfect Morcant" == 1, onField r "Dawn's Light Archer" == 1, r.pt "Serra Angel" == some (2, 2)],
  p "Ruling: Persist and +1/+1 counters" { field := ["Eirdu, Carrier of Dawn", "Bear Cub"], hand := ["Hero's Downfall", "Snakeskin Veil", "Stab"] }
    [.cast "Hero's Downfall", .pick ["Bear Cub"], .resolve, .cast "Snakeskin Veil", .pick ["Bear Cub"], .resolve, .cast "Stab", .pick ["Bear Cub"]]
    (fun r => [onField r "Bear Cub" == 1, r.pt "Bear Cub" == some (1, 1)]) (fix := turned "Eirdu, Carrier of Dawn"),
  p "Ruling: Persist and a second death" { field := ["Eirdu, Carrier of Dawn", "Bear Cub"], hand := ["Hero's Downfall", "Stab"] }
    [.cast "Hero's Downfall", .pick ["Bear Cub"], .resolve, .cast "Stab", .pick ["Bear Cub"]]
    (fun r => [yard r "Bear Cub" == 1]) (fix := turned "Eirdu, Carrier of Dawn"),
  { p "Ruling: Kinscaer Sentry's friend wasn't declared" { field := ["Kinscaer Sentry", "Bear Cub"], hand := ["Kinscaer Sentry", "Savannah Lions"] }
      [.attack ["Kinscaer Sentry", "Bear Cub"], .pick ["Kinscaer Sentry"], .pick ["Savannah Lions"]]
      fun r => [onField r "Kinscaer Sentry" == 2, inHand r "Savannah Lions" == 1] with unfinished := true },]

private def whenGone : List Test := [
  p "Ruling: Liminal Hold leaves before it resolves" { hand := ["Liminal Hold"], theirs := ["Serra Angel"], theirHand := ["Mortify"] }
    [.cast "Liminal Hold", .pick ["Serra Angel"]]
    (fun r => [onField r "Serra Angel" == 1, yard r "Liminal Hold" == 1, r.life 0 == 22])
    [.once "Liminal Hold", .cast "Mortify", .pick ["Liminal Hold"]],
  p "Ruling: Morningtide's Light and a token" { hand := ["Morningtide's Light", "Dragon Fodder"], field := ["Bear Cub"] }
    [.cast "Dragon Fodder", .resolve, .cast "Morningtide's Light", .pick ["Bear Cub", "Goblin"], .wait .endStep, .resolve]
    fun r => [onField r "Bear Cub" == 1, r.tapped "Bear Cub", onField r "Goblin" == 1],
  p "Ruling: Run Away Together and one creature that's gone" { field := ["Bear Cub"], hand := ["Run Away Together"], theirs := ["Serra Angel"], theirHand := ["Hero's Downfall"] }
    [.cast "Run Away Together", .pick ["Bear Cub", "Serra Angel"]]
    (fun r => [yard r "Bear Cub" == 1, inHand r "Serra Angel" 1 == 1]) [.cast "Hero's Downfall", .pick ["Bear Cub"]],
  p "Ruling: Meek Attack and a creature that came back" { field := ["Meek Attack"], hand := ["Bear Cub", "Dose of Dawnglow", "Stab"] }
    [.use "Meek Attack", .pick ["Bear Cub"], .resolve, .cast "Stab", .pick ["Bear Cub"], .resolve, .cast "Dose of Dawnglow", .pick ["Bear Cub"], .resolve, .wait .endStep, .wait .upkeep]
    fun r => [onField r "Bear Cub" == 1],
  p "Ruling: Unbury when one card is gone" { hand := ["Unbury"], yard := ["Swab Goblin", "Elder Auntie"], theirs := ["Dawnhand Dissident", "Bear Cub"] }
    [.cast "Unbury", .pick ["mode 1"], .pick ["Swab Goblin"], .pick ["Elder Auntie"]]
    (fun r => [exiled r "Swab Goblin" == 1, inHand r "Elder Auntie" == 1])
    [.use "Dawnhand Dissident" 1, .pick ["Swab Goblin"], .pick ["Bear Cub"]],
  p "Ruling: Requiting Hex without its target" { field := ["Swab Goblin"], hand := ["Requiting Hex"], theirs := ["Bear Cub"], theirHand := ["Unsummon"] }
    [.cast "Requiting Hex", .yes, .pick ["Bear Cub"], .pick ["Swab Goblin"]]
    (fun r => [r.life 0 == 20, inHand r "Bear Cub" 1 == 1]) [.cast "Unsummon", .pick ["Bear Cub"]],
  p "Ruling: Retched Wretch comes back only once" { field := ["Retched Wretch", "Gristle Glutton"], hand := ["Hero's Downfall", "Stab"] }
    [.cast "Hero's Downfall", .pick ["Retched Wretch"], .resolve, .use "Gristle Glutton", .pick ["Retched Wretch"], .cast "Stab", .pick ["Retched Wretch"]]
    (fun r => [onField r "Retched Wretch" == 0, yard r "Retched Wretch" == 1]) (fix := withCounters "Retched Wretch" .m1m1 1),
  p "Ruling: a champion that is countered" { field := ["Swab Goblin"], hand := ["Champion of the Weird", "Elder Auntie"], theirHand := ["Essence Scatter"] }
    [.cast "Champion of the Weird", .pick ["Elder Auntie"]]
    (fun r => [exiled r "Elder Auntie" == 1, yard r "Champion of the Weird" == 1]) [.cast "Essence Scatter"],
  p "Ruling: Prismabasher counts colors twice" { field := ["Savannah Lions", "Bear Cub"], hand := ["Prismabasher"], theirHand := ["Hero's Downfall"] }
    [.cast "Prismabasher", .pick ["Bear Cub", "Prismabasher"]]
    (fun r => [r.pt "Bear Cub" == some (3, 3), r.pt "Prismabasher" == some (7, 7)]) [.once "Prismabasher", .cast "Hero's Downfall", .pick ["Savannah Lions"]],
  p "Ruling: Grub copies a creature that dies" { field := ["Grub, Storied Matriarch", "Savannah Lions"] }
    [.attack ["Grub, Notorious Auntie"], .yes, .pick ["Savannah Lions"], .wait .endCombat]
    (fun r => [yard r "Savannah Lions" == 1, onField r "Savannah Lions" == 1, r.life 1 == 16]) (fix := turned "Grub, Storied Matriarch")]

private def copies : List Test := [
  p "Ruling: Brigid turns only once" { field := ["Brigid, Clachan's Heart", "Kirol, Attentive First-Year", "Bear Cub"] }
    [.wait .endStep, .wait .main1 true, .use "Kirol, Attentive First-Year", .pick ["Kirol, Attentive First-Year", "Bear Cub"], .yes, .yes]
    fun r => [onField r "Brigid, Doun's Mind" == 1],
  p "Ruling: Eirdu turns only once" { field := ["Eirdu, Carrier of Dawn", "Twinflame Travelers"] } (nextMain ++ [.yes, .yes])
    fun r => [onField r "Isilu, Carrier of Twilight" == 1],
  p "Ruling: Omni-Changeling as Catharsis" { field := only ["Island"] 2 ++ only ["Plains"] 3 ++ ["Catharsis"], hand := ["Omni-Changeling"], noLands := true }
    [.cast "Omni-Changeling", .pick [], .pick ["Catharsis"]] fun r => [onField r "Catharsis" == 2, onField r "Kithkin" == 2],
  p "Ruling: Raiding Schemes and an enchantment" { field := ["Raiding Schemes", "Swab Goblin", "Elder Auntie"], hand := ["Lasting Tarfire"] }
    [.cast "Lasting Tarfire", .yes, .pick ["Swab Goblin", "Elder Auntie"]]
    fun r => [onField r "Lasting Tarfire" == 2, r.tapped "Swab Goblin", r.tapped "Elder Auntie"],
  p "Ruling: two Raiding Schemes" { field := ["Raiding Schemes", "Raiding Schemes", "Swab Goblin", "Elder Auntie", "Hexing Squelcher", "Boldwyr Aggressor"], hand := ["Sear"], theirs := ["Serra Angel", "Shivan Dragon", "Curious Colossus"] }
    [.cast "Sear", .yes, .yes, .pick ["Serra Angel"], .pick ["Swab Goblin", "Elder Auntie"], .pick ["Hexing Squelcher", "Boldwyr Aggressor"], .pick ["Shivan Dragon"], .pick ["Curious Colossus"]]
    fun r => [yard r "Serra Angel" == 1, damageOn r "Shivan Dragon" == [4], damageOn r "Curious Colossus" == [4]],
  p "Ruling: Omni-Changeling copies nothing" { hand := ["Omni-Changeling"] } [.cast "Omni-Changeling"] fun r => [yard r "Omni-Changeling" == 1],
  p "Ruling: Omni-Changeling copies an enters ability" { hand := ["Omni-Changeling"], field := ["Rooftop Percher"] }
    [.cast "Omni-Changeling", .pick [], .pick ["Rooftop Percher"]]
    fun r => [r.life 0 == 23, onField r "Rooftop Percher" == 2],
  p "Ruling: Omni-Changeling enters with counters" { hand := ["Omni-Changeling"], field := ["Reluctant Dounguard"], theirs := ["Bear Cub"] }
    [.cast "Omni-Changeling", .pick [], .pick ["Reluctant Dounguard"]]
    fun r => [((r.named .battlefield "Reluctant Dounguard").map fun o => (r.game.env.chars o).power) == [some 4, some 2], (r.named .battlefield "Reluctant Dounguard").map (fun o => (r.game.env.chars o).hasKeyword .changeling) == [false, true]],
  p "Ruling: Mirrorform and an enters ability" { field := ["Bear Cub"], hand := ["Mirrorform"], theirs := ["Rooftop Percher"] }
    [.cast "Mirrorform", .pick ["Rooftop Percher"]] fun r => [onField r "Rooftop Percher" == 2, r.life 0 == 20],
  p "Ruling: Chronicle of Victory and a countered spell" { hand := ["Chronicle of Victory", "Swab Goblin"], library := ["Opt"], theirHand := ["Essence Scatter"] }
    [.cast "Chronicle of Victory", .pick ["Goblin"], .resolve, .cast "Swab Goblin"]
    (fun r => [yard r "Swab Goblin" == 1, inHand r "Opt" == 1]) [.cast "Essence Scatter"],
  p "Ruling: countering a spell that can't be countered" { field := ["Hexing Squelcher"], hand := ["Dragon Fodder"], library := ["Opt"], theirs := ["Glen Elendra Guardian"] }
    [.cast "Dragon Fodder"] (fun r => [onField r "Goblin" == 2, inHand r "Opt" == 1])
    [.use "Glen Elendra Guardian", .pick ["Dragon Fodder"]] (withCounters "Glen Elendra Guardian" .m1m1 1),
  p "Ruling: Glen Elendra's Answer counts abilities too" { hand := ["Glen Elendra's Answer"], theirs := ["Timid Shieldbearer"], theirHand := ["Opt"] }
    (theirMain ++ [.cast "Glen Elendra's Answer"]) (fun r => [onField r "Faerie" == 2, r.pt "Timid Shieldbearer" == some (2, 2)])
    [.wait .main1 true, .cast "Opt", .use "Timid Shieldbearer"],
  p "Ruling: Kindle the Inner Flame is exiled when countered" { field := ["Serra Angel", "Flamebraider", "Moonshadow"], hand := ["Flamekin Gildweaver"], yard := ["Kindle the Inner Flame"], theirHand := ["Negate"] }
    [.cast "Kindle the Inner Flame", .pick ["Serra Angel"]]
    (fun r => [exiled r "Kindle the Inner Flame" == 1, onField r "Serra Angel" == 1]) [.cast "Negate"],
  p "Ruling: Soulbright Seeker adds mana only once" { field := ["Soulbright Seeker"] ++ only ["Mountain"] 6, noLands := true }
    (List.replicate 9 [Say.use "Soulbright Seeker", .pick ["Soulbright Seeker"], .resolve]).flatten fun r => [tappedLands r == 5],
  p "Ruling: Flamebraider pays for an Elemental's ability" { field := ["Flamebraider", "Soulbright Seeker"], noLands := true }
    [.use "Soulbright Seeker", .pick ["Flamebraider"]] fun r => [r.has "Flamebraider" .trample],
  p "Ruling: Doran takes off generic mana only" { field := ["Doran, Besieged by Time", "Swamp", "Swamp"], hand := ["Dawnhand Dissident"], noLands := true }
    [.cast "Dawnhand Dissident"] fun r => [onField r "Dawnhand Dissident" == 1, tappedLands r == 1],
  p "Ruling: a creature that just arrived can convoke" { field := only ["Plains"] 4, hand := ["Savannah Lions", "Appeal to Eirdu"], noLands := true }
    [.cast "Savannah Lions", .resolve, .cast "Appeal to Eirdu", .pick ["Savannah Lions"], .pick ["Savannah Lions"]]
    fun r => [r.pt "Savannah Lions" == some (4, 2), r.tapped "Savannah Lions"],
  p "Ruling: a blocker can convoke" { field := only ["Plains"] 3 ++ ["Serra Angel"], hand := ["Appeal to Eirdu"], theirs := ["Curious Colossus"], noLands := true }
    [.wait .declareAttackers, .block [("Serra Angel", "Curious Colossus")], .wait .declareBlockers, .cast "Appeal to Eirdu", .pick ["Serra Angel"], .pick ["Serra Angel"], .wait .endCombat]
    (fun r => [damageOn r "Curious Colossus" == [6], yard r "Serra Angel" == 1, r.life 0 == 20]) [.wait .main1 true, .attack ["Curious Colossus"]],
  { name := "Ruling: High Perfect Morcant and two opponents"
    start := fun _ => position [{ field := rainbow, hand := [c "High Perfect Morcant"] }, { field := [c "Serra Angel", c "Bear Cub"] }, { field := [c "Serra Angel", c "Bear Cub"] }]
    script := [[.cast "High Perfect Morcant"], [.pick ["Serra Angel"]], [.pick ["Bear Cub"]]]
    checks := fun r => [("in turn order", r.asked == [1, 2]), ("one counter each", (r.named .battlefield "Serra Angel").map (fun o => (r.game.env.chars o).power) == [some 3, some 4]),
      ("the other", (r.named .battlefield "Bear Cub").map (fun o => (r.game.env.chars o).power) == [some 2, some 1])] }]

def lorwynRulings : List Test := types ++ damage ++ together ++ whenGone ++ copies

end MTG.Test
