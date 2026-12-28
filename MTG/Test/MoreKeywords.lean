import MTG.Test.Made

/-!
# One small scenario for every other keyword

These keywords are mostly shorthand for ordinary abilities, so each scenario checks that the longer
text does what rule 702 says.
-/

namespace MTG.Test
open MTG.Cards Made

/-- Attack with everything named, let the other player block, and look at the end of combat. -/
private def fight (name : String) (mine theirs : List Card) (attackers : List String)
    (blocks : List (String × String)) (checks : Result → List (String × Bool)) (unfinished := false) :
    Test :=
  k name [{ field := mine }, { field := theirs }]
    [[.attack attackers, .wait .endCombat], if blocks.isEmpty then [] else [.block blocks]] checks
    unfinished
private def wall (p t : Int := 0) : Card := cr "Wall" 1 p t
private def unblockable (what : String) (a : Ability) (blocker : Card := cr "Wall" 1 0 4)
    (land : List Card := []) : Test :=
  fight s!"{what}: can't be blocked" [cr "Runner" 1 2 2 [a]] (blocker :: land) ["Runner"]
    [(blocker.name, "Runner")] (fun r => [("hit", r.life 1 == 18)]) (unfinished := true)
private def artifactCreature (name : String) (p t : Int) (as : List Ability := []) : Card :=
  creature name [.generic 1] { types := [.artifact, .creature], subtypes := [.creature .golem] } p t as
private def equipment (name : String) (as : List Ability) : Card :=
  card name [.generic 1] { types := [.artifact], subtypes := [.artifact .equipment] } as
private def allTapped (r : Result) : Bool :=
  (r.named .battlefield "Forest" (some 0)).any fun o => (r.game.obj o).tapped

private def plain (name : String) (cost : Option ManaCost) (n : Int) (as : List Ability := []) : Face :=
  { name, manaCost := cost, line := { types := [.creature] }, abilities := as
    power := some n, toughness := some n }
private def truck : Card :=
  { front := { name := "Truck", manaCost := some [.generic 1], abilities := [kw .livingMetal]
               line := { types := [.artifact], subtypes := [.artifact .vehicle] }
               power := some 4, toughness := some 4 } }
private def ghoul : Card :=
  { front := plain "Ghoul" (some [.generic 3]) 2 [kw .disturb 0 (g 1)]
    back := some (plain "Ghost" none 3), layout := .transforming }
private def werewolf : Card :=
  { front := plain "Human" (some [.generic 1]) 1 [kw .dayboundAndNightbound]
    back := some (plain "Werewolf" none 4 [kw .dayboundAndNightbound]), layout := .transforming }
private def prism : Card :=
  creature "Prism" [.generic 3] { types := [.artifact, .creature] } 0 0 [kw .sunburst]

private def umbra : Card :=
  card "Umbra" [.generic 1] { types := [.enchantment], subtypes := [.enchantment .aura] }
    [.enchant (.type .creature), kw .umbraArmor]
private def garrison : Card :=
  card "Garrison" [.generic 1] { types := [.artifact], subtypes := [.artifact .fortification] }
    [kw .fortify 0 (g 1), static (.modifyAttached [.addAbility (.keyword { kind := .indestructible })])]
private def blade : Card :=
  creature "Blade" [.generic 1]
    { types := [.artifact, .creature], subtypes := [.artifact .equipment, .creature .golem] } 1 1
    [kw .reconfigure 0 (g 1), attachedGets 1 1]

def evasionTests : List Test := [
  unblockable "intimidate" (kw .intimidate),
  unblockable "fear" (kw .fear),
  unblockable "shadow" (kw .shadow),
  unblockable "horsemanship" (kw .horsemanship),
  unblockable "skulk" (kw .skulk) (blocker := wall 3 4),
  unblockable "landwalk" (kw .landwalk 0 [] (.subtype (.land .island))) (land := [island]),
  fight "landwalk needs the right land" [cr "Runner" 1 2 2 [kw .landwalk 0 [] (.subtype (.land .island))]]
    [wall 0 4, forest] ["Runner"] [("Wall", "Runner")] fun r => [("blocked", r.life 1 == 20)],
  fight "an artifact creature can block intimidate" [cr "Runner" 1 2 2 [kw .intimidate]] [artifactCreature "Golem" 0 4]
    ["Runner"] [("Golem", "Runner")] fun r => [("blocked", r.life 1 == 20)],
  fight "shadow can block only shadow" [cr "Runner" 1 2 2] [cr "Shade" 1 2 2 [kw .shadow]] ["Runner"]
    [("Shade", "Runner")] (fun r => [("hit", r.life 1 == 18)]) (unfinished := true),
  fight "decayed creatures can't block" [cr "Runner" 1 2 2] [cr "Zombie" 1 2 2 [kw .decayed]] ["Runner"]
    [("Zombie", "Runner")] (fun r => [("hit", r.life 1 == 18)]) (unfinished := true) ]

def combatKeywordTests : List Test := [
  fight "rampage" [cr "Beast" 1 3 9 [kw .rampage 2]] [cr "A" 1 1 9, cr "B" 1 1 9, cr "C" 1 1 9] ["Beast"]
    [("A", "Beast"), ("B", "Beast"), ("C", "Beast")] fun r => [("+4/+4", r.pt "Beast" == some (7, 13))],
  fight "flanking" [cr "Knight" 1 2 2 [kw .flanking]] [cr "Bear" 1 2 2] ["Knight"] [("Bear", "Knight")]
    fun r => [("knight lives", has r .battlefield "Knight"), ("bear doesn't", has r .graveyard "Bear")],
  fight "bushido" [cr "Samurai" 1 2 2 [kw .bushido 1]] [wall 0 9] ["Samurai"] [("Wall", "Samurai")]
    fun r => [("+1/+1", r.pt "Samurai" == some (3, 3))],
  fight "exalted twice" [cr "Knight" 1 2 2 [kw .exalted], cr "Squire" 1 1 1 [kw .exalted]] [] ["Knight"] []
    fun r => [("+2/+2", r.life 1 == 16)],
  fight "exalted needs a lone attacker" [cr "Knight" 1 2 2 [kw .exalted], cr "Squire" 1 1 1] [] ["Knight", "Squire"] []
    fun r => [("no bonus", r.life 1 == 17)],
  fight "annihilator" [cr "Titan" 1 1 1 [kw .annihilator 2]] (wastes 3) ["Titan"] []
    fun r => [("one left", r.count .battlefield "Forest" == 1)],
  fight "battle cry" [cr "Goblin" 1 1 1 [kw .battleCry], cr "Friend" 1 1 1] [] ["Goblin", "Friend"] []
    fun r => [("only the other", r.life 1 == 17)],
  fight "melee" [cr "Lord" 1 1 1 [kw .melee]] [] ["Lord"] [] fun r => [("one opponent", r.life 1 == 18)],
  fight "mentor" [cr "Major" 1 3 3 [kw .mentor], cr "Recruit" 1 1 1] [] ["Major", "Recruit"] []
    fun r => [("counter", r.counters "Recruit" .p1p1 == 1), ("damage", r.life 1 == 15)],
  fight "training" [cr "Pupil" 1 1 1 [kw .training], cr "Master" 1 3 3] [] ["Pupil", "Master"] []
    fun r => [("counter", r.counters "Pupil" .p1p1 == 1)],
  fight "training alone" [cr "Pupil" 1 1 1 [kw .training], cr "Master" 1 3 3] [] ["Pupil"] []
    fun r => [("attacked", r.life 1 == 19), ("no counter", r.counters "Pupil" .p1p1 == 0)],
  fight "afflict" [cr "Khenra" 1 1 1 [kw .afflict 3]] [wall 0 4] ["Khenra"] [("Wall", "Khenra")] fun r => [("lost life", r.life 1 == 17)],
  fight "renown" [cr "Hero" 1 1 1 [kw .renown 2]] [] ["Hero"] [] fun r => [("bigger", r.pt "Hero" == some (3, 3)),
    ("renowned", (r.named .battlefield "Hero").any fun o => (r.game.obj o).designations.contains "renowned")],
  fight "ingest" [cr "Eldrazi" 1 1 1 [kw .ingest]] [] ["Eldrazi"] [] fun r => [("exiled", r.game.exile.length == 1)],
  fight "poisonous" [cr "Snake" 1 1 1 [kw .poisonous 3]] [] ["Snake"] []
    fun r => [("poison", getCount (r.game.player 1).counters .poison == 3), ("and damage", r.life 1 == 19)],
  fight "toxic" [cr "Rat" 1 1 1 [kw .toxic 2]] [] ["Rat"] []
    fun r => [("poison", getCount (r.game.player 1).counters .poison == 2), ("and damage", r.life 1 == 19)],
  fight "infect on a player" [cr "Phage" 1 3 3 [kw .infect]] [] ["Phage"] []
    fun r => [("poison", getCount (r.game.player 1).counters .poison == 3), ("no damage", r.life 1 == 20)],
  fight "infect on a creature" [cr "Phage" 1 3 3 [kw .infect]] [wall 0 5] ["Phage"] [("Wall", "Phage")]
    fun r => [("counters", r.counters "Wall" .m1m1 == 3), ("size", r.pt "Wall" == some (-3, 2))],
  fight "wither" [cr "Rot" 1 3 3 [kw .wither]] [wall 0 5] ["Rot"] [("Wall", "Rot")]
    fun r => [("counters", r.counters "Wall" .m1m1 == 3)],
  k "firebending"
    [{ field := [cr "Zuko" 1 1 1 [kw .firebending 2, act [.mana [.colored .red, .colored .red]] (grow me 1)]] }, {}]
    [[.attack ["Zuko"], .wait .declareBlockers, .use "Zuko", .wait .endCombat]]
    fun r => [("mana lasted", r.life 1 == 18)],
  k "mobilize" [{ field := [cr "Khan" 1 1 1 [kw .mobilize 2]] }, {}] [[.attack ["Khan"], .wait .endCombat]]
    fun r => [("damage", r.life 1 == 17), ("two", r.count .battlefield "Warrior" == 2)],
  k "mobilized tokens are sacrificed" [{ field := [cr "Khan" 1 1 1 [kw .mobilize 2]] }, {}] [[.attack ["Khan"], .wait .upkeep]]
    fun r => [("gone", r.count .battlefield "Warrior" == 0)],
  k "decayed" [{ field := [cr "Zombie" 1 2 2 [kw .decayed]] }, {}] [[.attack ["Zombie"], .wait .main2]]
    fun r => [("hit", r.life 1 == 18), ("gone", has r .graveyard "Zombie")],
  k "living metal" [{ field := [truck] }, {}] [[.attack ["Truck"], .wait .upkeep]]
    fun r => [("attacked", r.life 1 == 16),
      ("not a creature now", (r.named .battlefield "Truck").any fun o => !(r.game.env.chars o).isCreature)] ]

def castingKeywordTests : List Test := [
  k "storm" [{ field := wastes 3, hand := [bolt "A" 1, bolt "B" 1, sorcery "Tempest" 1 [kw .storm, burn 1]] }, {}]
    [[.cast "A", .pick ["player 1"], .resolve, .cast "B", .pick ["player 1"], .resolve, .cast "Tempest"]]
    fun r => [("2 + 3", r.life 1 == 15)],
  k "buyback" [{ field := wastes 3, hand := [sorcery "Loop" 1 [kw .buyback 0 (g 2), burn 1]] }, {}]
    [[.cast "Loop", .yes]] fun r => [("cast", r.life 1 == 19), ("back", has r .hand "Loop"), ("paid", allTapped r)],
  k "entwine" [{ field := wastes 3, hand := [sorcery "Both" 1 [kw .entwine 0 (g 2),
        spellModes [mode (damageEach .opponents 3), mode (.gainLife .you 3)] 1 1]] }, {}]
    [[.cast "Both", .yes]] fun r => [("both modes", r.life 1 == 17 && r.life 0 == 23), ("paid", allTapped r)],
  k "convoke" [{ field := cr "A" 1 1 1 :: cr "B" 1 1 1 :: wastes 1, hand := [sorcery "Hymn" 3 [kw .convoke, burn 3]] }, {}]
    [[.cast "Hymn", .pick ["A", "B"]]] fun r => [("cast", r.life 1 == 17), ("tapped", r.tapped "A" && r.tapped "B")],
  k "improvise" [{ field := artifactCreature "Gear" 1 1 :: wastes 1, hand := [sorcery "Whir" 2 [kw .improvise, burn 3]] }, {}]
    [[.cast "Whir", .pick ["Gear"]]] fun r => [("cast", r.life 1 == 17), ("tapped", r.tapped "Gear")],
  k "delve" [{ field := wastes 1, graveyard := [bolt, bolt], hand := [sorcery "Dig" 3 [kw .delve, burn 3]] }, {}]
    [[.cast "Dig", .pick ["Bolt", "Bolt"]]] fun r => [("cast", r.life 1 == 17), ("exiled", r.game.exile.length == 2)],
  k "affinity" [{ field := [artifactCreature "Gear" 1 1, artifactCreature "Gear" 1 1], hand := [cr "Frogmite" 2 2 2 [kw .affinity 0 [] (.type .artifact)]] }, {}]
    [[.cast "Frogmite"]] fun r => [("free", has r .battlefield "Frogmite")],
  k "undaunted" [{ field := wastes 1, hand := [sorcery "Bold" 2 [kw .undaunted, burn 3]] }, {}]
    [[.cast "Bold"]] fun r => [("one less", r.life 1 == 17)],
  k "conspire" [{ field := creature "Elf" [.colored .green] { types := [.creature] } 1 1 :: creature "Elf" [.colored .green] { types := [.creature] } 1 1 :: wastes 1
                  hand := [card "Plot" [.colored .green] { types := [.sorcery] } [kw .conspire, burn 2]] }, {}]
    [[.cast "Plot", .yes, .pick ["Elf", "Elf"]]] fun r => [("twice", r.life 1 == 16), ("tapped", r.tapped "Elf")],
  k "casualty" [{ field := cr "Goon" 1 2 2 :: wastes 1, hand := [sorcery "Hit" 1 [kw .casualty 2, burn 2]] }, {}]
    [[.cast "Hit", .yes, .pick ["Goon"]]] fun r => [("twice", r.life 1 == 16), ("sacrificed", has r .graveyard "Goon")],
  k "bargain" [{ field := artifactCreature "Gear" 1 1 :: wastes 1
                 hand := [sorcery "Deal" 1 [kw .bargain, burn (.ite (.paid "bargained") 5 1)]] }, {}]
    [[.cast "Deal", .yes, .pick ["Gear"]]] fun r => [("more", r.life 1 == 15), ("sacrificed", has r .graveyard "Gear")],
  k "teamwork" [{ field := cr "A" 1 2 2 :: cr "B" 1 2 2 :: wastes 1
                  hand := [sorcery "Rally" 1 [kw .teamwork 4, burn (.ite (.paid "teamwork") 5 1)]] }, {}]
    [[.cast "Rally", .yes, .pick ["A", "B"]]] fun r => [("more", r.life 1 == 15), ("tapped", r.tapped "A" && r.tapped "B")],
  k "spectacle" [{ field := wastes 2, hand := [bolt, sorcery "Show" 5 [kw .spectacle 0 (g 1), burn 2]] }, {}]
    [[.cast "Bolt", .pick ["player 1"], .resolve, .cast "Show" 1]] fun r => [("cast", r.life 1 == 15)],
  k "evoke" [{ field := wastes 1, hand := [cr "Mull" 5 4 4 [kw .evoke 0 (g 1), etb (.gainLife .you 2)]] }, {}]
    [[.cast "Mull" 1]] fun r => [("entered", r.life 0 == 22), ("sacrificed", has r .graveyard "Mull")],
  k "dash" [{ field := wastes 1, hand := [cr "Raider" 4 3 3 [kw .dash 0 (g 1)]] }, {}]
    [[.cast "Raider" 1, .resolve, .attack ["Raider"], .wait .upkeep]] fun r => [("haste", r.life 1 == 17), ("back", has r .hand "Raider")],
  k "blitz" [{ field := wastes 1, hand := [cr "Racer" 4 3 3 [kw .blitz 0 (g 1)]], library := [bolt] }, {}]
    [[.cast "Racer" 1, .resolve, .attack ["Racer"], .wait .upkeep]]
    fun r => [("haste", r.life 1 == 17), ("gone", has r .graveyard "Racer"), ("drew", has r .hand "Bolt")],
  k "warp" [{ field := wastes 4, hand := [cr "Pod" 4 3 3 [kw .warp 0 (g 1), etb (.gainLife .you 1)]] }, {}]
    [[.cast "Pod" 1, .wait .upkeep, .wait .main1 true, .cast "Pod"]]
    fun r => [("next turn", r.game.turn == 7), ("twice", r.life 0 == 22), ("in play", has r .battlefield "Pod")],
  k "impending" [{ field := wastes 1, hand := [cr "Overlord" 6 5 5 [kw .impending 2 (g 1)]] }, {}]
    [[.cast "Overlord" 1]] fun r => [("two counters", r.counters "Overlord" (.named "time") == 2),
      ("not a creature", (r.named .battlefield "Overlord").any fun o => !(r.game.env.chars o).isCreature)],
  k "impending ends" [{ field := wastes 1, hand := [cr "Overlord" 6 5 5 [kw .impending 2 (g 1)]] }, {}]
    [[.cast "Overlord" 1, .wait .upkeep true, .wait .endStep true, .wait .upkeep]] fun r => [("a creature", r.pt "Overlord" == some (5, 5)
      && (r.named .battlefield "Overlord").any fun o => (r.game.env.chars o).isCreature)],
  k "jump-start" [{ field := wastes 1, hand := [forest], graveyard := [sorcery "Leap" 1 [kw .jumpStart, burn 2]] }, {}]
    [[.cast "Leap", .pick ["Forest"]]] fun r => [("cast", r.life 1 == 18), ("exiled", has r .exile "Leap"), ("discarded", has r .graveyard "Forest")],
  k "retrace" [{ field := wastes 1, hand := [forest], graveyard := [sorcery "Again" 1 [kw .retrace, burn 2]] }, {}]
    [[.cast "Again", .pick ["Forest"]]] fun r => [("cast", r.life 1 == 18), ("still there", has r .graveyard "Again")],
  k "escape" [{ field := wastes 1, graveyard := [cr "Titan" 5 6 6 [kw .escape 0 (g 1 ++ [.exileFrom .graveyard 2 .any])], bolt, bolt] }, {}]
    [[.cast "Titan", .pick ["Bolt", "Bolt"]]] fun r => [("in play", has r .battlefield "Titan"), ("exiled", r.game.exile.length == 2)],
  k "disturb" [{ field := wastes 1, graveyard := [ghoul] }, {}]
    [[.cast "Ghoul"]] fun r => [("back face", r.pt "Ghost" == some (3, 3))],
  k "mayhem" [{ field := cr "Outlet" 1 1 1 [act [.discard 1 .any] (.gainLife .you 1)] :: wastes 1
                hand := [sorcery "Chaos" 4 [kw .mayhem 0 (g 1), burn 2]] }, {}]
    [[.use "Outlet", .pick ["Chaos"], .resolve, .cast "Chaos"]] fun r => [("cast", r.life 1 == 18)],
  k "mayhem only if it was discarded this turn"
    [{ field := wastes 1, graveyard := [sorcery "Chaos" 4 [kw .mayhem 0 (g 1), burn 2]] }, {}]
    [[.cast "Chaos"]] (fun r => [("not cast", r.life 1 == 20)]) (unfinished := true),
  k "harmonize" [{ field := cr "Singer" 1 3 3 :: wastes 1, graveyard := [sorcery "Song" 2 [kw .harmonize 0 (g 4), burn 2]] }, {}]
    [[.cast "Song", .pick ["Singer"]]] fun r => [("cast", r.life 1 == 18), ("tapped", r.tapped "Singer"), ("exiled", has r .exile "Song")],
  k "beam me up" [{ field := cr "Kirk" 1 3 3 :: wastes 1, graveyard := [sorcery "Transport" 5 [kw .beamMeUp 0 (g 1), burn 2]] }, {}]
    [[.cast "Transport", .pick ["Kirk"]]] fun r => [("cast", r.life 1 == 18), ("returned", has r .hand "Kirk"), ("exiled", has r .exile "Transport")],
  k "prowl" [{ field := cr "Thief" 1 1 1 [] [.rogue] :: wastes 1, hand := [cr "Boss" 4 3 3 [kw .prowl 0 (g 1)] [.rogue]] }, {}]
    [[.attack ["Thief"], .wait .main2, .cast "Boss" 1]] fun r => [("cast", has r .battlefield "Boss")],
  k "freerunning" [{ field := cr "Ezio" 1 1 1 [] [.assassin] :: wastes 1, hand := [sorcery "Leap" 4 [kw .freerunning 0 (g 1), burn 2]] }, {}]
    [[.attack ["Ezio"], .wait .main2, .cast "Leap" 1]] fun r => [("cast", r.life 1 == 17)],
  k "web-slinging" [{ field := cr "Aunt" 1 1 1 [act [.tap] .skip] :: wastes 1, hand := [cr "Spider" 4 3 3 [kw .webSlinging 0 (g 1)]] }, {}]
    [[.use "Aunt", .resolve, .cast "Spider" 1, .pick ["Aunt"]]] fun r => [("cast", has r .battlefield "Spider"), ("returned", has r .hand "Aunt")],
  k "awaken" [{ field := island :: wastes 3, hand := [sorcery "Wake" 1 (Ability.altText .awaken (g 3)
        (mode (.draw .you 1)) (mode (.draw .you 1 >> Ability.awakenLand 3 0) [tgt (.type .land &&& .controlledBy .you)]))] }, {}]
    [[.cast "Wake" 1, .pick ["Island"]]] fun r => [("land creature", r.pt "Island" == some (3, 3)), ("drew", r.handSize 0 == 1)],
  k "extort" [{ field := [cr "Priest" 1 1 1 [kw .extort], plains, plains], hand := [cr "Bear" 1 2 2] }, {}]
    [[.cast "Bear", .yes]] fun r => [("drained", r.life 1 == 19 && r.life 0 == 21)] ]

private def killIt (name : String) (c : Card) (more : List Say) (checks : Result → List (String × Bool))
    (field : List Card := []) (graveyard : List Card := []) : Test :=
  k name [{ field := c :: field ++ wastes 2, hand := [kill, kill], graveyard }, {}]
    [[.cast "Kill", .pick [c.name]] ++ more] checks

def permanentMoreTests : List Test := [
  killIt "persist" (cr "Imp" 1 2 2 [kw .persist]) [] fun r => [("smaller", r.pt "Imp" == some (1, 1))],
  killIt "persist works once" (cr "Imp" 1 2 2 [kw .persist]) [.resolve, .cast "Kill", .pick ["Imp"]] fun r => [("dead", has r .graveyard "Imp")],
  killIt "undying" (cr "Wolf" 1 2 2 [kw .undying]) [] fun r => [("bigger", r.pt "Wolf" == some (3, 3))],
  killIt "undying works once" (cr "Wolf" 1 2 2 [kw .undying]) [.resolve, .cast "Kill", .pick ["Wolf"]] fun r => [("dead", has r .graveyard "Wolf")],
  killIt "afterlife" (cr "Monk" 1 2 2 [kw .afterlife 2]) [] fun r => [("spirits", r.count .battlefield "Spirit" == 2), ("fly", r.has "Spirit" .flying)],
  killIt "soulshift" (cr "Kami" 1 2 2 [kw .soulshift 3]) [.pick ["Small"], .yes] (graveyard := [cr "Small" 3 1 1 [] [.spirit], cr "Large" 4 1 1 [] [.spirit]])
    fun r => [("returned", has r .hand "Small")],
  killIt "umbra armor" (cr "Bear" 1 2 2) [] (field := [umbra])
    fun r => [("not attached here", has r .graveyard "Umbra")],
  k "umbra armor saves the creature"
    [{ field := cr "Bear" 1 2 2 :: wastes 2, hand := [kill, umbra] }, {}]
    [[.cast "Umbra", .pick ["Bear"], .resolve, .cast "Kill", .pick ["Bear"]]]
    fun r => [("alive", has r .battlefield "Bear"), ("aura gone", has r .graveyard "Umbra")],
  k "modular" [{ field := artifactCreature "Gear" 1 1 :: wastes 2, hand := [artifactCreature "Bot" 0 0 [kw .modular 2], kill] }, {}]
    [[.cast "Bot", .resolve, .cast "Kill", .pick ["Bot"], .pick ["Gear"], .yes]] fun r => [("moved", r.counters "Gear" .p1p1 == 2)],
  k "sunburst" [{ field := [forest, island, forest], hand := [prism] }, {}]
    [[.cast "Prism"]] fun r => [("two colors", r.counters "Prism" .p1p1 == 2)],
  k "bloodthirst" [{ field := wastes 2, hand := [bolt, cr "Ogre" 1 1 1 [kw .bloodthirst 2]] }, {}]
    [[.cast "Bolt", .pick ["player 1"], .resolve, .cast "Ogre"]] fun r => [("counters", r.pt "Ogre" == some (3, 3))],
  k "no bloodthirst without damage" [{ field := wastes 2, hand := [cr "Ogre" 1 1 1 [kw .bloodthirst 2]] }, {}]
    [[.cast "Ogre"]] fun r => [("none", r.pt "Ogre" == some (1, 1))],
  k "graft" [{ field := wastes 2, hand := [cr "Plax" 1 0 0 [kw .graft 2], cr "Bear" 1 2 2] }, {}]
    [[.cast "Plax", .resolve, .cast "Bear", .yes]] fun r => [("moved one", r.pt "Plax" == some (1, 1) && r.pt "Bear" == some (3, 3))],
  k "vanishing" [{ field := wastes 1, hand := [cr "Flicker" 1 3 3 [kw .vanishing 2]] }, {}]
    [[.cast "Flicker", .wait .main1 true, .wait .endStep true, .wait .main1 true, .wait .endStep true, .wait .main1 true]]
    fun r => [("two upkeeps", r.game.turn == 9 && has r .graveyard "Flicker")],
  k "fading" [{ field := wastes 1, hand := [cr "Fader" 1 3 3 [kw .fading 1]] }, {}]
    [[.cast "Fader", .wait .endStep true, .wait .main1 true, .wait .endStep true, .wait .main1 true]]
    fun r => [("sacrificed the turn after the last counter", r.game.turn == 9 && has r .graveyard "Fader")],
  k "fading: still there without counters" [{ field := wastes 1, hand := [cr "Fader" 1 3 3 [kw .fading 1]] }, {}]
    [[.cast "Fader", .wait .endStep true, .wait .main1 true]]
    fun r => [("alive", r.game.turn == 7 && has r .battlefield "Fader" && r.counters "Fader" (.named "fade") == 0)],
  k "cumulative upkeep" [{ field := cr "Glacier" 1 3 3 [kw .cumulativeUpkeep 0 (g 1)] :: wastes 3 }, {}]
    [[.wait .upkeep true, .yes, .wait .endStep true, .wait .upkeep true, .yes, .wait .main1 true]]
    fun r => [("alive", has r .battlefield "Glacier"), ("age", r.counters "Glacier" (.named "age") == 2),
      ("paid two", ((r.named .battlefield "Forest").filter fun o => (r.game.obj o).tapped).length == 2)],
  k "cumulative upkeep: all or nothing" [{ field := cr "Glacier" 1 3 3 [kw .cumulativeUpkeep 0 (g 1)] :: wastes 1 }, {}]
    [[.wait .upkeep true, .yes, .wait .endStep true, .wait .upkeep true, .yes, .wait .main1 true]]
    fun r => [("gone", has r .graveyard "Glacier"), ("nothing paid", !r.tapped "Forest")],
  k "riot: a counter" [{ field := wastes 1, hand := [cr "Rioter" 1 2 2 [kw .riot]] }, {}] [[.cast "Rioter", .yes]]
    fun r => [("bigger", r.pt "Rioter" == some (3, 3)), ("no haste", !r.has "Rioter" .haste)],
  k "riot: haste" [{ field := wastes 1, hand := [cr "Rioter" 1 2 2 [kw .riot]] }, {}] [[.cast "Rioter", .no]]
    fun r => [("same size", r.pt "Rioter" == some (2, 2)), ("haste", r.has "Rioter" .haste)],
  k "unleash" [{ field := wastes 1, hand := [cr "Devil" 1 2 2 [kw .unleash]] }, {}] [[.cast "Devil", .yes]]
    fun r => [("bigger", r.pt "Devil" == some (3, 3)), ("can't block", (r.named .battlefield "Devil").any fun o => (r.game.env.chars o).quality .cantBlock)],
  k "evolve" [{ field := cr "Slug" 1 2 2 [kw .evolve] :: wastes 2, hand := [cr "Tall" 1 1 3, cr "Same" 1 3 3] }, {}]
    [[.cast "Tall", .resolve, .cast "Same"]] fun r => [("once", r.counters "Slug" .p1p1 == 1)],
  k "increment" [{ field := cr "Slug" 1 2 2 [kw .increment] :: wastes 5, hand := [sorcery "Big" 3 [burn 1], sorcery "Small" 2 [burn 1]] }, {}]
    [[.cast "Big", .resolve, .cast "Small"]] fun r => [("once", r.counters "Slug" .p1p1 == 1)],
  k "exploit" [{ field := cr "Fodder" 1 1 1 :: wastes 1, hand := [cr "Vulture" 1 2 2 [kw .exploit]] }, {}] [[.cast "Vulture", .yes, .pick ["Fodder"]]]
    fun r => [("sacrificed", has r .graveyard "Fodder")],
  k "fabricate counters" [{ field := wastes 1, hand := [cr "Maker" 1 1 1 [kw .fabricate 2]] }, {}] [[.cast "Maker", .pick ["put counters on it"]]]
    fun r => [("size", r.pt "Maker" == some (3, 3))],
  k "fabricate Servos" [{ field := wastes 1, hand := [cr "Maker" 1 1 1 [kw .fabricate 2]] }, {}] [[.cast "Maker", .pick ["create Servos"]]]
    fun r => [("two", r.count .battlefield "Servo" == 2)],
  k "ravenous" [{ field := wastes 5, hand := [creature "Bug" [.x] { types := [.creature] } 0 0 [kw .ravenous]] }, {}]
    [[.cast "Bug", .num 5]] fun r => [("size", r.pt "Bug" == some (5, 5)), ("drew", r.handSize 0 == 1)],
  k "ravenous below five" [{ field := wastes 4, hand := [creature "Bug" [.x] { types := [.creature] } 0 0 [kw .ravenous]] }, {}]
    [[.cast "Bug", .num 4]] fun r => [("size", r.pt "Bug" == some (4, 4)), ("no card", r.handSize 0 == 0)],
  k "unearth" [{ field := wastes 1, graveyard := [cr "Rot" 3 3 3 [kw .unearth 0 (g 1)]] }, {}]
    [[.use "Rot", .resolve, .attack ["Rot"], .wait .upkeep]] fun r => [("haste", r.life 1 == 17), ("exiled", has r .exile "Rot")],
  k "an unearthed creature that dies is exiled" [{ field := wastes 2, hand := [kill], graveyard := [cr "Rot" 3 3 3 [kw .unearth 0 (g 1)]] }, {}]
    [[.use "Rot", .resolve, .cast "Kill", .pick ["Rot"]]] fun r => [("exiled", has r .exile "Rot")],
  k "scavenge" [{ field := cr "Bear" 1 2 2 :: wastes 1, graveyard := [cr "Corpse" 3 3 1 [kw .scavenge 0 (g 1)]] }, {}]
    [[.use "Corpse", .pick ["Bear"]]] fun r => [("three counters", r.pt "Bear" == some (5, 5)), ("exiled", has r .exile "Corpse")],
  k "embalm" [{ field := wastes 1, graveyard := [creature "Mummy" [.generic 2, .colored .green] { types := [.creature], subtypes := [.creature .cat] } 3 3 [kw .embalm 0 (g 1)]] }, {}]
    [[.use "Mummy"]] fun r => [("token", r.pt "Mummy" == some (3, 3)),
      ("white Zombie Cat without a mana cost", (r.named .battlefield "Mummy").any fun o => let c := r.game.env.chars o
        c.colors == [.white] && c.hasSubtype (.creature .zombie) && c.hasSubtype (.creature .cat) && c.manaCost.isNone)],
  k "eternalize" [{ field := wastes 1, graveyard := [creature "Mummy" [.colored .green] { types := [.creature], subtypes := [.creature .cat] } 1 1 [kw .eternalize 0 (g 1)]] }, {}]
    [[.use "Mummy"]] fun r => [("4/4", r.pt "Mummy" == some (4, 4)), ("black", (r.named .battlefield "Mummy").any fun o => (r.game.env.chars o).colors == [.black])],
  k "dredge" [{ field := cr "Seer" 1 1 1 [act [.tap] (.draw .you 1)] :: [], graveyard := [sorcery "Loam" 2 [kw .dredge 3, burn 1]] }, {}]
    [[.use "Seer", .pick ["Loam"]]] fun r => [("returned", has r .hand "Loam"), ("milled three", (r.game.player 0).graveyard.length == 3), ("no draw", r.handSize 0 == 1)],
  k "reinforce" [{ field := cr "Bear" 1 2 2 :: wastes 1, hand := [cr "Backup" 3 1 1 [kw .reinforce 2 (g 1)]] }, {}]
    [[.use "Backup", .pick ["Bear"]]] fun r => [("counters", r.pt "Bear" == some (4, 4)), ("discarded", has r .graveyard "Backup")],
  k "transmute" [{ field := wastes 3, hand := [sorcery "Clue" 2 [kw .transmute 0 (g 3), burn 1]], library := [cr "Three" 3 1 1, cr "Two" 2 1 1] }, {}]
    [[.use "Clue", .pick ["Two"]]] fun r => [("found", has r .hand "Two")],
  k "outlast" [{ field := cr "Monk" 1 1 1 [kw .outlast 0 (g 1)] :: wastes 1 }, {}] [[.use "Monk"]] fun r => [("counter", r.pt "Monk" == some (2, 2)), ("tapped", r.tapped "Monk")],
  k "fortify" [{ field := garrison :: wastes 1 }, {}]
    [[.use "Garrison", .pick ["Forest"]]] fun r => [("attached", r.has "Forest" .indestructible)],
  k "reconfigure" [{ field := blade :: cr "Bear" 1 2 2 :: wastes 1 }, {}]
    [[.use "Blade", .pick ["Bear"]]] fun r => [("equipped", r.pt "Bear" == some (3, 3)),
      ("not a creature", (r.named .battlefield "Blade").any fun o => !(r.game.env.chars o).isCreature)],
  k "reconfigure back" [{ field := blade :: cr "Bear" 1 2 2 :: wastes 2 }, {}]
    [[.use "Blade", .pick ["Bear"], .resolve, .use "Blade" 1]] fun r => [("alone", r.pt "Bear" == some (2, 2)),
      ("a creature again", (r.named .battlefield "Blade").any fun o => (r.game.env.chars o).isCreature)],
  k "saddle" [{ field := [cr "Horse" 1 3 3 [kw .saddle 2, .triggered { event := .attacks .self, whenever := .designated "saddled", body := Body.of (.gainLife .you 1) }], cr "Rider" 1 2 2] }, {}]
    [[.use "Horse", .pick ["Rider"], .resolve, .attack ["Horse"], .wait .endCombat]] fun r => [("saddled", r.life 0 == 21), ("tapped", r.tapped "Rider")],
  k "living weapon, For Mirrodin!, job select"
    [{ field := wastes 3, hand := [equipment "Flayer" [kw .livingWeapon, attachedGets 1 1], equipment "Axe" [kw .forMirrodin, attachedGets 1 1], equipment "Staff" [kw .jobSelect, attachedGets 1 1]] }, {}]
    [[.cast "Flayer", .resolve, .cast "Axe", .resolve, .cast "Staff"]]
    fun r => [("germ", r.pt "Phyrexian Germ" == some (1, 1)), ("rebel", r.pt "Rebel" == some (3, 3)), ("hero", r.pt "Hero" == some (2, 2))],
  k "phasing out" [{ field := [cr "Phantom" 1 2 2 [kw .phasing]] }, {}] [[.wait .main1 true, .wait .endStep true, .wait .main1 true]]
    fun r => [("out", r.game.turn == 7 && !has r .battlefield "Phantom")],
  k "phasing in" [{ field := [cr "Phantom" 1 2 2 [kw .phasing]] }, {}] [[.wait .endStep true, .wait .main1 true, .wait .endStep true, .wait .main1 true]]
    fun r => [("back in", r.game.turn == 9 && has r .battlefield "Phantom")],
  k "not bought back, because it doesn't resolve" [{ field := wastes 4, hand := [sorcery "Loop" 1 [kw .buyback 0 (g 2), spell (.destroy T) [tgt .creature]]] }, { field := [bear] ++ wastes 1, hand := [instant "Save" 1 [spell (.toHand T) [tgt .creature]]] }]
    [[.cast "Loop", .yes, .pick ["Bear"]], [.cast "Save", .pick ["Bear"]]] fun r => [("in the graveyard", has r .graveyard "Loop" && has r .hand "Bear")],
  k "the city's blessing in time" [{ field := cr "Sun" 1 1 1 [kw .ascend, .triggered { event := .enters (.land &&& .yours), whenever := .playerHas .you "city's blessing", body := Body.of (.gainLife .you 5) }] :: wastes 8, hand := [forest] }, {}]
    [[.play "Forest"]] fun r => [("the tenth permanent counts", r.life 0 == 25)],
  k "ascend" [{ field := cr "Sun" 1 1 1 [kw .ascend, static (.modifySelf [.modPT 3 3]) (.playerHas .you "city's blessing")] :: wastes 8, hand := [forest] }, {}]
    [[.play "Forest"]] fun r => [("blessed", r.pt "Sun" == some (4, 4))],
  k "daybound" [{ field := [werewolf] }, {}]
    [[.wait .endStep, .wait .main1]] fun r => [("night falls after a turn without spells", r.game.turn == 6 && r.game.night == some true && r.pt "Werewolf" == some (4, 4))],
  k "read ahead" [{ field := wastes 1, hand := [card "Chronicle" [.generic 1] { types := [.enchantment], subtypes := [.enchantment .saga] }
        [kw .readAhead, .triggered { event := .chapter [1], body := Body.of (.gainLife .you 1) }, .triggered { event := .chapter [2], body := Body.of (.gainLife .you 10) },
         .triggered { event := .chapter [3], body := Body.of (.gainLife .you 100) }]] }, {}]
    [[.cast "Chronicle", .num 2]] fun r => [("only chapter two", r.life 0 == 30), ("counters", r.counters "Chronicle" .lore == 2)],
  k "changeling" [{ field := cr "Shape" 1 1 1 [kw .changeling] :: card "Lord" [.generic 1] { types := [.enchantment] } [static (.modify (.subtype (.creature .goblin)) [.modPT 1 1])] :: [] }, {}]
    [[]] fun r => [("a goblin too", r.pt "Shape" == some (2, 2))] ]

private def make (f : Face) (n : Amount := 1) : Card := sorcery "Make" 1 [spell (.create .you n f)]
/-- Create a token and use its ability. -/
private def useToken (f : Face) (lands : Nat) (more : List Say) (checks : Result → List (String × Bool))
    (field : List Card := []) (hand library : List Card := []) : Test :=
  k s!"{f.name} token" [{ field := field ++ wastes (lands + 1), hand := make f :: hand, library }, {}]
    [[.cast "Make", .resolve] ++ more] checks
private def roleOn (f : Face) (pt : Int × Int) : Test :=
  let tale := sorcery "Tale" 1 [spell (.create .you 1 f >> .attach .it (.target 0)) [tgt (.type .creature)]]
  k s!"{f.name} Role" [{ field := cr "Bear" 1 2 2 :: wastes 1, hand := [tale] }, {}]
    [[.cast "Tale", .pick ["Bear"]]] fun r => [("size", r.pt "Bear" == some pt), ("there", has r .battlefield f.name)]
private def promise (name : String) (e : Effect) (checks : Result → List (String × Bool)) : Test :=
  k s!"gift: {name}" [{ field := wastes 1, hand := [sorcery "Present" 1 (Ability.giftSpell e (.gainLife .you 1))] }, {}]
    [[.cast "Present", .yes]] fun r => ("spell", r.life 0 == 21) :: checks r

/-- Predefined tokens, gifts and keyword actions that are written as effects. -/
def vocabularyTests : List Test :=
  let stone := card "Stone" [.generic 1] { types := [.artifact] } [act (g 1) Act.harness,
    .whenHarnessed [.triggered { event := .gainsLife .you, body := Body.of (.draw .you 1) }]]
  let join := sorcery "Join" 1 [spell (Act.assimilateCard (.all .graveyard (.type .creature)))]
  let accuse := sorcery "Accuse" 1 [spell (Act.suspect T) [tgt (.type .creature)]]
  let clear := sorcery "Clear" 1 [spell (Act.unsuspect T) [tgt (.type .creature)]]
  let thor := creature "Thor" [.colored .red] { supertypes := [.legendary], types := [.creature] } 5 5
  let banner := card "Banner" [.generic 1] { types := [.enchantment] }
    [static (.modify .outlaw [.modPT 1 1]), static (.modify .worthy [.modPT 2 2])]
  let ember := card "Ember" [.colored .red] { types := [.sorcery] } [burn 1]
  let role (f : Face) := sorcery f.name 1 [spell (.create .you 1 f >> .attach .it (.target 0)) [tgt (.type .creature)]]
  [
  promise "a Food" Ability.giftFood fun r => [("theirs", r.count .battlefield "Food" (some 1) == 1)],
  promise "a tapped Fish" Ability.giftFish fun r => [("theirs", r.count .battlefield "Fish" (some 1) == 1 && r.tapped "Fish")],
  promise "a Treasure" Ability.giftTreasure fun r => [("theirs", r.count .battlefield "Treasure" (some 1) == 1)],
  promise "an Octopus" Ability.giftOctopus fun r => [("theirs", r.count .battlefield "Octopus" (some 1) == 1 && r.pt "Octopus" == some (8, 8))],
  promise "an extra turn" Ability.giftTurn fun r => [("theirs", r.game.extraTurns == [1])],
  k "gift on a permanent" [{ field := wastes 1, hand := [cr "Host" 1 2 2 (Ability.gift Ability.giftCard)] }, {}]
    [[.cast "Host", .yes]] fun r => [("they drew", r.handSize 1 == 1)],
  k "learn" [{ field := wastes 1, hand := [sorcery "Class" 1 [spell Act.learn], forest], library := [bolt] }, {}]
    [[.cast "Class", .yes]] fun r => [("discarded", has r .graveyard "Forest"), ("drew", has r .hand "Bolt")],
  k "fateseal" [{ field := wastes 1, hand := [sorcery "Doom" 1 [spell (Act.fateseal 1)]] }, { library := [bolt "Top", bolt "Next"] }]
    [[.cast "Doom", .pick ["Top"]]] fun r => [("the next card is on top", ((r.game.player 1).library.head?.map fun o => (r.game.obj o).card.name) == some "Next")],
  k "harness" [{ field := stone :: doer "Healer" (.gainLife .you 1) :: wastes 3 }, {}]
    [[.use "Healer", .resolve, .use "Stone", .resolve, .use "Healer"]] fun r => [("only once harnessed", r.life 0 == 22 && r.handSize 0 == 1)],
  k "blight" [{ field := cr "Bear" 1 2 2 :: wastes 1, hand := [sorcery "Rot" 1 [spell (Act.blight 1)]] }, {}]
    [[.cast "Rot"]] fun r => [("counter", r.counters "Bear" .m1m1 == 1)],
  k "assimilate a card" [{ field := wastes 1, graveyard := [cr "Locutus" 4 3 3], hand := [join] }, {}]
    [[.cast "Join"]] fun r => [("bigger", r.pt "Locutus" == some (4, 4)), ("a Borg", (r.named .battlefield "Locutus").any fun o =>
      let c := r.game.env.chars o; c.hasType .artifact && c.hasSubtype (.creature .borg) && !c.hasSubtype (.creature .human))],
  k "no longer suspected" [{ field := cr "Butler" 1 2 2 :: wastes 2, hand := [accuse, clear] }, {}]
    [[.cast "Accuse", .pick ["Butler"], .resolve, .cast "Clear", .pick ["Butler"]]] fun r => [("no menace", !r.has "Butler" .menace)],
  k "outlaws and worthy creatures" [{ field := [cr "Jack" 1 1 1 [] [.pirate], thor, banner] }, {}]
    [[]] fun r => [("outlaw", r.pt "Jack" == some (2, 2)), ("worthy", r.pt "Thor" == some (7, 7))],
  useToken Token.gold 0 [.cast "Bolt", .pick ["player 1"]] (hand := [bolt]) fun r => [("paid with it", r.life 1 == 17 && !has r .battlefield "Gold")],
  useToken Token.blood 1 [.use "Blood"] (hand := [bolt]) (library := [cr "New" 1 1 1]) fun r => [("looted", has r .graveyard "Bolt" && has r .hand "New")],
  useToken Token.powerstone 0 [.cast "Gear"] (hand := [artifactCreature "Gear" 1 1]) fun r => [("artifacts only", has r .battlefield "Gear")],
  useToken Token.powerstone 0 [.cast "Bolt"] (hand := [bolt]) fun r => [("not for a Bolt", has r .hand "Bolt" && has r .battlefield "Powerstone")],
  useToken Token.walker 0 [] fun r => [("2/2", r.pt "Walker" == some (2, 2))],
  useToken Token.shard 2 [.use "Shard"] fun r => [("drew", r.handSize 0 == 1), ("gone", !has r .battlefield "Shard")],
  useToken Token.junk 0 [.use "Junk", .resolve, .play "Swamp"] (library := [swamp]) fun r => [("played from exile", has r .battlefield "Swamp")],
  useToken Token.lander 2 [.use "Lander", .pick ["Island"]] (library := [island]) fun r => [("land", has r .battlefield "Island" && r.tapped "Island")],
  useToken Token.mutagen 1 [.use "Mutagen", .pick ["Bear"]] (field := [cr "Bear" 1 2 2]) fun r => [("counter", r.pt "Bear" == some (3, 3))],
  useToken Token.map 1 [.use "Map", .pick ["Bear"]] (field := [cr "Bear" 1 2 2]) (library := [forest]) fun r => [("explored", has r .hand "Forest")],
  useToken Token.vibranium 0 [.cast "Gear"] (hand := [artifactCreature "Gear" 1 1]) fun r => [("artifacts only", has r .battlefield "Gear"), ("tough", r.has "Vibranium" .indestructible)],
  useToken Token.heartwood 0 [.cast "Ember"] (hand := [ember]) fun r => [("red mana", r.life 1 == 19)],
  roleOn Token.cursed (1, 1), roleOn Token.monster (3, 3), roleOn Token.royal (3, 3), roleOn Token.sorcerer (3, 3),
  roleOn Token.virtuous (3, 3), roleOn Token.wicked (3, 3), roleOn Token.youngHero (2, 2),
  k "a second Role replaces the first" [{ field := cr "Bear" 1 2 2 :: wastes 2, hand := [role Token.wicked, role Token.cursed] }, {}]
    [[.cast "Wicked", .pick ["Bear"], .resolve, .cast "Cursed", .pick ["Bear"]]]
    fun r => [("size", r.pt "Bear" == some (1, 1)), ("the old one died", r.life 1 == 19)] ]

def moreKeywordTests : List Test :=
  vocabularyTests ++
  evasionTests ++ combatKeywordTests ++ castingKeywordTests ++ permanentMoreTests

end MTG.Test
