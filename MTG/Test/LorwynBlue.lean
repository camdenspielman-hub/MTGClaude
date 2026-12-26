import MTG.Test.Lorwyn

/-! # Scenarios for Lorwyn Eclipsed: blue cards -/

namespace MTG.Test
open MTG.Cards

/-- The other player's turn, at a time when this player can act. -/
def theirMain : List Say := [.wait .endStep, .wait .upkeep, .wait .main1]

/-- The cards on top of a library. -/
def onTop (r : Result) (n : Nat) (p : PlayerId := 0) : List String :=
  ((r.game.player p).library.take n).map fun o => (r.game.obj o).card.name

def lorwynBlue : List Test := [
  p "Aquitect's Defenses" { field := ["Bear Cub"], hand := ["Aquitect's Defenses"] } [.cast "Aquitect's Defenses", .pick ["Bear Cub"]]
    fun r => [r.pt "Bear Cub" == some (3, 4), r.has "Bear Cub" .hexproof],
  p "Aquitect's Defenses, later" { field := ["Bear Cub"], hand := ["Aquitect's Defenses"] } [.cast "Aquitect's Defenses", .pick ["Bear Cub"], .wait .endStep, .wait .upkeep]
    fun r => [r.pt "Bear Cub" == some (3, 4), !r.has "Bear Cub" .hexproof],
  p "Blossombind" { hand := ["Blossombind"], theirs := ["Serra Angel"] } [.cast "Blossombind", .pick ["Serra Angel"], .wait .endStep, .wait .draw] fun r => [r.tapped "Serra Angel"],
  p "Blossombind stops counters" { field := ["Bear Cub"], hand := ["Blossombind", "Druid of the Cowl", "Fake Your Own Death"], yard := ["Evershrike's Gift"] }
    [.cast "Blossombind", .pick ["Bear Cub"], .resolve, .use "Evershrike's Gift"] fun r => [r.pt "Bear Cub" == some (2, 2), r.tapped "Bear Cub"],
  p "Champions of the Shoal" { field := ["Adept Watershaper"], hand := ["Champions of the Shoal"], theirs := ["Serra Angel"] }
    [.cast "Champions of the Shoal", .pick ["Adept Watershaper"], .pick ["Serra Angel"]]
    fun r => [exiled r "Adept Watershaper" == 1, r.tapped "Serra Angel", r.counters "Serra Angel" .stun == 1],
  p "Champions of the Shoal becomes tapped" { field := ["Champions of the Shoal"], theirs := ["Serra Angel"] }
    [.attack ["Champions of the Shoal"], .pick ["Serra Angel"], .wait .endCombat] fun r => [r.tapped "Serra Angel", r.life 1 == 16],
  p "Disruptor of Currents" { hand := ["Disruptor of Currents"], theirs := ["Phyrexian Arena"] } [.cast "Disruptor of Currents", .pick ["Phyrexian Arena"]]
    fun r => [inHand r "Phyrexian Arena" 1 == 1],
  p "Flitterwing Nuisance" { field := ["Flitterwing Nuisance", "Bear Cub"] }
    [.use "Flitterwing Nuisance", .resolve, .attack ["Flitterwing Nuisance", "Bear Cub"], .wait .endCombat]
    (fun r => [r.handSize 0 == 2, r.pt "Flitterwing Nuisance" == some (2, 2)]) (fix := withCounters "Flitterwing Nuisance" .m1m1 1),
  p "Glamer Gifter" { field := ["Bear Cub"], hand := ["Glamer Gifter"] } [.cast "Glamer Gifter", .pick ["Bear Cub"]]
    fun r => [r.pt "Bear Cub" == some (4, 4), hasType r "Bear Cub" .goblin, hasType r "Bear Cub" .bear],
  p "Glamermite taps" { hand := ["Glamermite"], theirs := ["Serra Angel"] } [.cast "Glamermite", .pick ["mode 0"], .pick ["Serra Angel"]] fun r => [r.tapped "Serra Angel"],
  p "Glamermite untaps" { field := ["Bear Cub"], hand := ["Glamermite"] } [.cast "Glamermite", .pick ["mode 1"], .pick ["Bear Cub"]]
    (fun r => [!r.tapped "Bear Cub"]) (fix := tappedAtFirst "Bear Cub"),
  p "Glen Elendra Guardian" { field := ["Glen Elendra Guardian"], theirHand := ["Opt"] } [.use "Glen Elendra Guardian", .pick ["Opt"]]
    (fun r => [yard r "Opt" == 1, r.handSize 1 == 1, r.pt "Glen Elendra Guardian" == some (3, 4)]) [.cast "Opt"] (withCounters "Glen Elendra Guardian" .m1m1 1),
  p "Glen Elendra's Answer" { hand := ["Glen Elendra's Answer"], theirs := ["Timid Shieldbearer"], theirHand := ["Opt"] } (theirMain ++ [.cast "Glen Elendra's Answer"])
    (fun r => [onField r "Faerie" == 2, yard r "Opt" == 1, r.pt "Timid Shieldbearer" == some (2, 2), r.has "Faerie" .flying])
    [.wait .main1 true, .use "Timid Shieldbearer", .cast "Opt"],
  p "Gravelgill Scoundrel" { field := ["Gravelgill Scoundrel", "Bear Cub"], theirs := ["Serra Angel"] }
    [.attack ["Gravelgill Scoundrel"], .yes, .pick ["Bear Cub"], .wait .endCombat] fun r => [r.life 1 == 19, r.tapped "Bear Cub", !canBlock r "Serra Angel" "Gravelgill Scoundrel"],
  p "Harmonized Crescendo" { field := ["Goldmeadow Nomad", "Timid Shieldbearer", "Clachan Festival", "Bear Cub"], hand := ["Harmonized Crescendo"] }
    [.cast "Harmonized Crescendo", .pick ["Bear Cub"], .pick ["Kithkin"]] fun r => [r.handSize 0 == 3, tappedLands r == 5],
  p "Illusion Spinners" { field := ["Glamermite"], hand := ["Illusion Spinners"] } (theirMain ++ [.cast "Illusion Spinners"])
    fun r => [onField r "Illusion Spinners" == 1, r.has "Illusion Spinners" .hexproof, r.game.turn == 6],
  { p "Illusion Spinners without a Faerie" { hand := ["Illusion Spinners"] } (theirMain ++ [.cast "Illusion Spinners", .wait .main1 true, .cast "Bear Cub"])
      fun r => [onField r "Illusion Spinners" == 1, r.game.turn ≥ 7] with unfinished := true },
  p "Illusion Spinners, tapped" { field := ["Illusion Spinners"] } [.attack ["Illusion Spinners"], .wait .endCombat] fun r => [!r.has "Illusion Spinners" .hexproof, r.life 1 == 16],
  p "Kulrath Mystic" { field := ["Kulrath Mystic"], hand := ["Serra Angel"] } [.cast "Serra Angel"] fun r => [r.pt "Kulrath Mystic" == some (4, 4), r.has "Kulrath Mystic" .vigilance],
  p "Kulrath Mystic and a cheap spell" { field := ["Kulrath Mystic"], hand := ["Bear Cub"] } [.cast "Bear Cub"] fun r => [r.pt "Kulrath Mystic" == some (2, 4)],
  p "Loch Mare" { hand := ["Loch Mare"], theirs := ["Serra Angel"] }
    [.cast "Loch Mare", .resolve, .use "Loch Mare" 0, .resolve, .use "Loch Mare" 1, .pick ["Serra Angel"]]
    fun r => [r.handSize 0 == 1, r.tapped "Serra Angel", r.counters "Serra Angel" .stun == 1, r.pt "Loch Mare" == some (4, 5)],
  p "Lofty Dreams" { field := ["Bear Cub"], hand := ["Lofty Dreams"] } [.cast "Lofty Dreams", .pick ["Bear Cub"]]
    fun r => [r.pt "Bear Cub" == some (4, 4), r.has "Bear Cub" .flying, r.handSize 0 == 1],
  p "Mirrorform" { field := ["Bear Cub", "Phyrexian Arena"], hand := ["Mirrorform"], theirs := ["Serra Angel"] } [.cast "Mirrorform", .pick ["Serra Angel"]]
    fun r => [r.count .battlefield "Serra Angel" (some 0) == 2, landCount r == 15],
  p "Noggle the Mind" { hand := ["Noggle the Mind"], theirs := ["Serra Angel"] } [.cast "Noggle the Mind", .pick ["Serra Angel"]]
    fun r => [r.pt "Serra Angel" == some (1, 1), hasType r "Serra Angel" .noggle, !hasType r "Serra Angel" .angel, !r.has "Serra Angel" .flying,
      (r.named .battlefield "Serra Angel").all fun o => (r.game.env.chars o).colors.isEmpty],
  p "Oko, Lorwyn Liege, +2" { field := ["Oko, Lorwyn Liege", "Bear Cub"] } [.use "Oko, Lorwyn Liege" 0, .pick ["Bear Cub"], .wait .endStep, .wait .upkeep]
    (fun r => [hasType r "Bear Cub" .goblin, r.counters "Oko, Lorwyn Liege" .loyalty == 5]) (fix := withCounters "Oko, Lorwyn Liege" .loyalty 3),
  p "Oko, Lorwyn Liege, +1" { field := ["Oko, Lorwyn Liege"], theirs := ["Serra Angel"] } [.use "Oko, Lorwyn Liege" 1, .pick ["Serra Angel"], .wait .endStep, .wait .upkeep]
    (fun r => [r.pt "Serra Angel" == some (2, 4)]) (fix := withCounters "Oko, Lorwyn Liege" .loyalty 3),
  p "Oko turns" { field := ["Oko, Lorwyn Liege"] } (nextMain ++ [.yes])
    (fun r => [r.counters "Oko, Shadowmoor Scion" .loyalty == 3]) (fix := withCounters "Oko, Lorwyn Liege" .loyalty 3),
  p "Oko, Shadowmoor Scion, −1" { field := ["Oko, Lorwyn Liege"], library := ["Opt", "Bear Cub", "Stab"] } [.use "Oko, Shadowmoor Scion" 0, .pick ["Opt", "Bear Cub", "Stab"], .pick ["Bear Cub"]]
    (fun r => [inHand r "Bear Cub" == 1, yard r "Opt" == 1, yard r "Stab" == 1]) (fix := turned "Oko, Lorwyn Liege" ∘ withCounters "Oko, Lorwyn Liege" .loyalty 3),
  p "Oko, Shadowmoor Scion, −3" { field := ["Oko, Lorwyn Liege"] } [.use "Oko, Shadowmoor Scion" 1]
    (fun r => [onField r "Elk" == 2, r.pt "Elk" == some (3, 3)]) (fix := turned "Oko, Lorwyn Liege" ∘ withCounters "Oko, Lorwyn Liege" .loyalty 3),
  p "Oko, Shadowmoor Scion, −6" { field := ["Oko, Lorwyn Liege", "Bear Cub", "Serra Angel"] } [.use "Oko, Shadowmoor Scion" 2, .pick ["Bear"]]
    (fun r => [r.pt "Bear Cub" == some (5, 5), r.has "Bear Cub" .hexproof, r.has "Bear Cub" .vigilance, r.pt "Serra Angel" == some (4, 4)])
    (fix := turned "Oko, Lorwyn Liege" ∘ withCounters "Oko, Lorwyn Liege" .loyalty 7),
  p "Omni-Changeling" { hand := ["Omni-Changeling"], theirs := ["Serra Angel"] } [.cast "Omni-Changeling", .pick ["Serra Angel"]]
    fun r => [r.count .battlefield "Serra Angel" (some 0) == 1, (r.named .battlefield "Serra Angel" (some 0)).all fun o => (r.game.env.chars o).hasSubtype (.creature .goblin)],
  p "Pestered Wellguard" { field := ["Pestered Wellguard"] } [.attack ["Pestered Wellguard"], .wait .endCombat] fun r => [onField r "Faerie" == 1],
  p "Rime Chill" { field := ["Bear Cub", "Serra Angel"], hand := ["Rime Chill"], theirs := ["Swab Goblin", "Savannah Lions"] }
    [.cast "Rime Chill", .pick ["Swab Goblin", "Savannah Lions"]]
    fun r => [tappedLands r == 5, r.tapped "Swab Goblin", r.counters "Swab Goblin" .stun == 1, r.counters "Savannah Lions" .stun == 1, r.handSize 0 == 1],
  p "Rimefire Torque" { hand := ["Rimefire Torque", "Summit Sentinel", "Bear Cub"] }
    [.cast "Rimefire Torque", .pick ["Elemental"], .resolve, .cast "Summit Sentinel", .resolve, .cast "Bear Cub"] fun r => [r.counters "Rimefire Torque" (.named "charge") == 1],
  p "Rimefire Torque copies" { field := ["Rimefire Torque"], hand := ["Burst Lightning", "Burst Lightning"] }
    [.use "Rimefire Torque", .resolve, .cast "Burst Lightning", .pick ["player 1"], .resolve, .cast "Burst Lightning", .pick ["player 1"]]
    (fun r => [r.life 1 == 14]) (fix := withCounters "Rimefire Torque" (.named "charge") 3),
  p "Rimekin Recluse" { hand := ["Rimekin Recluse"], theirs := ["Serra Angel"] } [.cast "Rimekin Recluse", .pick ["Serra Angel"]] fun r => [inHand r "Serra Angel" 1 == 1],
  p "Shinestriker" { field := ["Bear Cub", "Serra Angel"], hand := ["Shinestriker"] } [.cast "Shinestriker"] fun r => [r.handSize 0 == 3],
  p "Silvergill Mentor" { hand := ["Silvergill Mentor", "Wanderbrine Preacher"] } [.cast "Silvergill Mentor", .pick ["mode 0"], .pick ["Wanderbrine Preacher"]]
    fun r => [onField r "Merfolk" == 1, tappedLands r == 2],
  p "Silvergill Peddler" { field := ["Silvergill Peddler"], hand := ["Opt"] } [.attack ["Silvergill Peddler"], .pick ["Opt"], .wait .endCombat] fun r => [yard r "Opt" == 1, r.handSize 0 == 1],
  p "Spell Snare" { hand := ["Spell Snare"], theirHand := ["Bear Cub"] } [.cast "Spell Snare", .pick ["Bear Cub"]] (fun r => [yard r "Bear Cub" == 1]) [.wait .main1 true, .cast "Bear Cub"],
  { p "Spell Snare and a spell with mana value 1" { hand := ["Spell Snare"], theirHand := ["Opt"] } [.cast "Spell Snare", .pick ["Opt"]] (fun r => [inHand r "Spell Snare" == 1]) [.cast "Opt"]
    with unfinished := true },
  p "Stratosoarer" { field := ["Bear Cub"], hand := ["Stratosoarer"] } [.cast "Stratosoarer", .pick ["Bear Cub"]] fun r => [r.has "Bear Cub" .flying],
  p "Stratosoarer cycled" { hand := ["Stratosoarer"], library := ["Opt", "Forest"] } [.use "Stratosoarer", .pick ["Forest"]] fun r => [inHand r "Forest" == 1, yard r "Stratosoarer" == 1],
  p "Summit Sentinel" { field := ["Summit Sentinel"], hand := ["Hero's Downfall"] } [.cast "Hero's Downfall", .pick ["Summit Sentinel"]] fun r => [r.handSize 0 == 1],
  p "Sunderflock" { field := ["Kithkeeper", "Bear Cub"], hand := ["Sunderflock"], theirs := ["Serra Angel", "Phyrexian Arena"] } [.cast "Sunderflock"]
    fun r => [tappedLands r == 2, inHand r "Bear Cub" == 1, inHand r "Serra Angel" 1 == 1, onField r "Kithkeeper" == 1, onField r "Phyrexian Arena" == 1],
  p "Swat Away a creature" { hand := ["Swat Away"], theirs := ["Serra Angel"] } [.cast "Swat Away", .pick ["Serra Angel"]] (fun r => [onTop r 1 1 == ["Serra Angel"], tappedLands r == 4])
    [.pick ["top"]],
  p "Swat Away a spell" { hand := ["Swat Away"], theirHand := ["Opt"] } [.cast "Swat Away", .pick ["Opt"]] (fun r => [onTop r 1 1 != ["Opt"], inLibrary r "Opt" == 1, r.handSize 1 == 0])
    [.cast "Opt", .pick ["bottom"]],
  p "Swat Away an attacker" { hand := ["Swat Away"], theirs := ["Serra Angel"] } [.wait .endStep, .wait .declareAttackers, .cast "Swat Away", .pick ["Serra Angel"]]
    (fun r => [tappedLands r == 2, onField r "Serra Angel" == 0]) [.wait .main1 true, .attack ["Serra Angel"]],
  p "Sygg, Wanderwine Wisdom" { field := ["Bear Cub"], hand := ["Sygg, Wanderwine Wisdom"], theirs := ["Serra Angel"] }
    [.cast "Sygg, Wanderwine Wisdom", .pick ["Bear Cub"], .resolve, .attack ["Bear Cub"], .wait .endCombat]
    fun r => [r.handSize 0 == 1, !canBlock r "Serra Angel" "Sygg, Wanderwine Wisdom"],
  p "Sygg turns" { field := ["Sygg, Wanderwine Wisdom", "Bear Cub"], theirs := ["Serra Angel"] } (nextMain ++ [.yes, .pick ["Bear Cub"]])
    fun r => [onField r "Sygg, Wanderbrine Shield" == 1, !canBlock r "Serra Angel" "Bear Cub", !canBlock r "Serra Angel" "Sygg, Wanderbrine Shield"],
  p "Sygg turns twice" { field := ["Sygg, Wanderwine Wisdom", "Bear Cub"], theirs := ["Serra Angel"] } (nextMain ++ [.yes, .pick ["Bear Cub"]] ++ nextMain ++ [.yes, .pick ["Bear Cub"], .attack ["Bear Cub"], .wait .endCombat])
    fun r => [onField r "Sygg, Wanderwine Wisdom" == 1, canBlock r "Serra Angel" "Bear Cub", r.life 1 == 18, r.handSize 0 == 3],
  p "Tanufel Rimespeaker" { field := ["Tanufel Rimespeaker"], hand := ["Serra Angel"] } [.cast "Serra Angel"] fun r => [r.handSize 0 == 1],
  p "Temporal Cleansing" { hand := ["Temporal Cleansing"], theirs := ["Serra Angel"] } [.cast "Temporal Cleansing", .pick ["Serra Angel"]]
    (fun r => [(onTop r 2 1)[1]? == some "Serra Angel"]) [.pick ["second from the top"]],
  p "Thirst for Identity" { hand := ["Thirst for Identity"], library := ["Bear Cub", "Opt", "Stab"] } [.cast "Thirst for Identity", .yes]
    fun r => [r.handSize 0 == 2, yard r "Bear Cub" == 1],
  p "Thirst for Identity without a creature" { hand := ["Thirst for Identity"], library := ["Bear Cub", "Opt", "Stab"] } [.cast "Thirst for Identity", .no, .pick ["Opt", "Stab"]]
    fun r => [inHand r "Bear Cub" == 1, r.handSize 0 == 1],
  p "Unexpected Assistance" { hand := ["Unexpected Assistance"], library := ["Bear Cub", "Opt", "Stab"] } [.cast "Unexpected Assistance", .pick ["Opt"]]
    fun r => [r.handSize 0 == 2, yard r "Opt" == 1],
  p "Unwelcome Sprite" { field := ["Unwelcome Sprite"], hand := ["Stab"], library := ["Bear Cub", "Opt"], theirs := ["Savannah Lions"] }
    (theirMain ++ [.cast "Stab", .pick ["Savannah Lions"], .pick ["Bear Cub", "Opt"]]) fun r => [yard r "Bear Cub" == 1, yard r "Opt" == 1],
  p "Unwelcome Sprite on your turn" { field := ["Unwelcome Sprite"], hand := ["Bear Cub"], library := ["Stab"] } [.cast "Bear Cub"] fun r => [onTop r 1 == ["Stab"], !r.asked.contains 0],
  p "Wanderwine Distracter" { field := ["Wanderwine Distracter"], theirs := ["Serra Angel"] } [.attack ["Wanderwine Distracter"], .pick ["Serra Angel"], .wait .endCombat]
    fun r => [r.pt "Serra Angel" == some (1, 4)],
  p "Wanderwine Farewell" { field := ["Adept Watershaper"], hand := ["Wanderwine Farewell"], theirs := ["Serra Angel", "Phyrexian Arena"] }
    [.cast "Wanderwine Farewell", .pick ["Serra Angel", "Phyrexian Arena"]] fun r => [onField r "Merfolk" == 2, r.handSize 1 == 2],
  p "Wanderwine Farewell without a Merfolk" { hand := ["Wanderwine Farewell"], theirs := ["Serra Angel"] } [.cast "Wanderwine Farewell", .pick ["Serra Angel"]]
    fun r => [onField r "Merfolk" == 0, r.handSize 1 == 1],
  p "Wild Unraveling" { field := ["Serra Angel"], hand := ["Wild Unraveling"], theirHand := ["Bear Cub"] } [.cast "Wild Unraveling", .pick ["mode 0"], .pick ["Bear Cub"]]
    (fun r => [yard r "Bear Cub" == 1, r.pt "Serra Angel" == some (2, 2)]) [.wait .main1 true, .cast "Bear Cub"] ]

end MTG.Test
