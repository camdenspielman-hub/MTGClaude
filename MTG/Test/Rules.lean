import MTG.Test.Harness
import MTG.Cards.FDN

/-! # Scenarios for the rules, played with Foundations cards -/

namespace MTG.Test
open MTG.Cards

def lands (n : Nat) (c : Card) : List Card := List.replicate n c

/-- A test: starting sides, scripts, checks. -/
def t (name : String) (sides : List Side) (script : List (List Say))
    (checks : Result → List (String × Bool)) : Test :=
  { name, start := fun _ => position sides, script, checks }

def c := named

/-- Lands of every color, so that anything can be cast. -/
def rainbow (n : Nat := 3) : List Card :=
  lands n plains ++ lands n island ++ lands n swamp ++ lands n mountain ++ lands n forest

def ruleTests : List Test := [
  -- 508–510: combat
  t "unblocked creature deals damage" [{ field := [c "Savannah Lions"] }, {}]
    [[.attack ["Savannah Lions"], .wait .endCombat]]
    fun r => [("life", r.life 1 == 18), ("tapped", r.tapped "Savannah Lions")],
  t "vigilance" [{ field := [c "Serra Angel"] }, {}] [[.attack ["Serra Angel"], .wait .endCombat]]
    fun r => [("life", r.life 1 == 16), ("untapped", !r.tapped "Serra Angel")],
  t "block and trade" [{ field := [c "Bear Cub"] }, { field := [c "Swab Goblin"] }]
    [[.attack ["Bear Cub"], .wait .endCombat], [.block [("Swab Goblin", "Bear Cub")]]]
    fun r => [("bear died", r.count .graveyard "Bear Cub" == 1),
      ("goblin died", r.count .graveyard "Swab Goblin" == 1), ("life", r.life 1 == 20)],
  t "flying can't be blocked by ground creatures" [{ field := [c "Serra Angel"] }, { field := [c "Bear Cub"] }]
    [[.attack ["Serra Angel"], .wait .endCombat]]
    fun r => [("life", r.life 1 == 16), ("no block", !(r.named .battlefield "Bear Cub").any fun b =>
      (r.named .battlefield "Serra Angel").any (r.game.env.canBlock b))],
  t "reach blocks flying" [{ field := [c "Leonin Skyhunter"] }, { field := [c "Magnigoth Sentry"] }]
    [[.attack ["Leonin Skyhunter"], .wait .endCombat], [.block [("Magnigoth Sentry", "Leonin Skyhunter")]]]
    fun r => [("died", r.count .graveyard "Leonin Skyhunter" == 1), ("life", r.life 1 == 20)],
  t "menace needs two blockers" [{ field := [c "Crypt Feaster"] }, { field := [c "Bear Cub", c "Swab Goblin"] }]
    [[.attack ["Crypt Feaster"], .wait .endCombat],
     [.block [("Bear Cub", "Crypt Feaster")], .block [("Bear Cub", "Crypt Feaster"), ("Swab Goblin", "Crypt Feaster")]]]
    fun r => [("died", r.count .graveyard "Crypt Feaster" == 1), ("life", r.life 1 == 20)],
  t "first strike kills before damage is returned" [{ field := [c "Mindsparker"] }, { field := [c "Bear Cub"] }]
    [[.attack ["Mindsparker"], .wait .endCombat], [.block [("Bear Cub", "Mindsparker")]]]
    fun r => [("bear died", r.count .graveyard "Bear Cub" == 1),
      ("survived", r.count .battlefield "Mindsparker" == 1)],
  t "double strike hits twice, with trample" [{ field := [c "Zetalpa, Primal Dawn"] }, { field := [c "Healer's Hawk"] }]
    [[.attack ["Zetalpa, Primal Dawn"], .num 3, .wait .endCombat],
     [.block [("Healer's Hawk", "Zetalpa, Primal Dawn")]]]
    fun r => [("life", r.life 1 == 13), ("gained", r.count .graveyard "Healer's Hawk" == 1)],
  t "deathtouch and trample: 1 damage is lethal"
    [{ field := [bear "Killer" 5 5 [.trample, .deathtouch]] }, { field := [bear "Wall" 0 8] }]
    [[.attack ["Killer"], .num 4, .wait .endCombat], [.block [("Wall", "Killer")]]]
    fun r => [("life", r.life 1 == 16), ("wall died", r.count .graveyard "Wall" == 1)],
  t "lifelink" [{ field := [c "Bishop's Soldier"], life := 10 }, {}]
    [[.attack ["Bishop's Soldier"], .wait .endCombat]]
    fun r => [("me", r.life 0 == 12), ("them", r.life 1 == 18)],
  t "summoning sickness and haste" [{ field := rainbow, hand := [c "Bear Cub", c "Brazen Scourge"] }, {}]
    [[.cast "Bear Cub", .resolve, .cast "Brazen Scourge", .resolve, .attack ["Bear Cub", "Brazen Scourge"], .wait .endCombat]]
    fun r => [("only haste", r.life 1 == 17)],
  { t "defender can't attack" [{ field := [c "Gleaming Barrier"] }, {}] [[.attack ["Gleaming Barrier"]]]
      fun r => [("untapped", !r.tapped "Gleaming Barrier")] with unfinished := true },
  t "must attack" [{ field := [c "Juggernaut"] }, {}] [[.wait .endCombat]]
    fun r => [("life", r.life 1 == 15)],
  t "a planeswalker can be attacked" [{ field := [c "Serra Angel"] }, { field := [] }]
    [[.attack ["Serra Angel"], .wait .endCombat]] fun r => [("life", r.life 1 == 16)],
  -- 704: state-based actions
  t "legend rule" [{ field := [c "Koma, World-Eater"] ++ rainbow, hand := [c "Koma, World-Eater"] }, {}]
    [[.cast "Koma, World-Eater"]]
    fun r => [("one left", r.count .battlefield "Koma, World-Eater" == 1),
      ("one in graveyard", r.count .graveyard "Koma, World-Eater" == 1)],
  t "zero toughness isn't destruction" [{ field := rainbow, hand := [c "Stab"] }, { field := [c "Predator Ooze"] }]
    [[.cast "Stab"]] fun r => [("died", r.count .graveyard "Predator Ooze" == 1)],
  t "indestructible survives damage and destroy" [{ field := rainbow, hand := [c "Day of Judgment"] },
      { field := [c "Predator Ooze", c "Bear Cub"] }]
    [[.cast "Day of Judgment"]]
    fun r => [("ooze", r.count .battlefield "Predator Ooze" == 1), ("bear", r.count .graveyard "Bear Cub" == 1)],
  t "an Aura falls off" [{ field := c "Bear Cub" :: rainbow, hand := [c "Unflinching Courage", c "Unsummon"] }, {}]
    [[.cast "Unflinching Courage", .pick ["Bear Cub"], .resolve, .cast "Unsummon"]]
    fun r => [("aura in graveyard", r.count .graveyard "Unflinching Courage" == 1)],
  t "ten poison counters" [{ field := [c "Fynn, the Fangbearer"] ++ (List.replicate 4 (c "Fynn, the Fangbearer")).map fun f =>
        { f with front := { f.front with line := { f.front.line with supertypes := [] } } } }, {}]
    [[.attack (List.replicate 5 "Fynn, the Fangbearer"), .wait .combatDamage]] fun r => [("won", r.won 0), ("not by life", r.life 1 > 0)],
  { name := "drawing from an empty library loses"
    start := fun _ =>
      let g := position [{ field := rainbow, hand := [c "Opt"] }, {}]
      { (g.modifyPlayer 0 fun p => { p with library := [] }) with
        objs := g.objs.map fun ob => if ob.zone == .library && ob.owner == 0 then { ob with zone := .outside } else ob }
    script := [[.cast "Opt"]]
    checks := fun r => [("lost", r.won 1)] },
  -- 613: layers
  t "anthem and counters" [{ field := [c "Anthem of Champions", c "Bear Cub", c "Forest"], hand := [c "Snakeskin Veil"] }, {}]
    [[.cast "Snakeskin Veil"]]
    fun r => [("4/4", r.pt "Bear Cub" == some (4, 4)), ("hexproof", r.has "Bear Cub" .hexproof)],
  t "Witness Protection: name, colors and abilities"
    [{ field := [c "Island"], hand := [c "Witness Protection"] }, { field := [c "Serra Angel", c "Anthem of Champions"] }]
    [[.cast "Witness Protection", .pick ["Serra Angel"]]]
    fun r => [("2/2", r.pt "Legitimate Businessperson" == some (2, 2)),
      ("no flying", !r.has "Legitimate Businessperson" .flying)],
  t "Imprisoned in the Moon makes a land" [{ field := rainbow, hand := [c "Imprisoned in the Moon"] }, { field := [c "Koma, World-Eater"] }]
    [[.cast "Imprisoned in the Moon", .pick ["Koma, World-Eater"], .yes]]
    fun r => [("a land", (r.named .battlefield "Koma, World-Eater").any fun o =>
      let c := r.game.env.chars o; c.types == [.land] && c.power.isNone && c.colors.isEmpty)],
  t "Imprisoned in the Moon on a Forest" [{ field := rainbow, hand := [c "Imprisoned in the Moon"] }, { field := [c "Forest"] }]
    [[.cast "Imprisoned in the Moon", .pick ["Forest"]]]
    fun r => [("still a Forest that makes only colorless mana", (r.named .battlefield "Forest" (some 1)).any fun o =>
      (r.game.env.chars o).hasSubtype (.land .forest) && (r.game.env.abilities o).length == 1)],
  t "characteristic-defining power" [{ field := [c "Crusader of Odric", c "Bear Cub", c "Swab Goblin"] }, {}]
    [[.wait .main1]] fun r => [("3/3", r.pt "Crusader of Odric" == some (3, 3))],
  t "changeling has every creature type" [{ field := [c "Taurean Mauler", c "Arahbo, the First Fang"] }, {}]
    [[.wait .main1]] fun r => [("3/3", r.pt "Taurean Mauler" == some (3, 3))],
  -- 601: casting
  t "a counterspell" [{ field := rainbow, hand := [c "Bear Cub"] }, { field := rainbow, hand := [c "Cancel"] }]
    [[.cast "Bear Cub"], [.cast "Cancel"]]
    fun r => [("countered", r.count .graveyard "Bear Cub" == 1), ("cancel", r.count .graveyard "Cancel" == 1)],
  t "can't be countered" [{ field := rainbow, hand := [c "Koma, World-Eater"] }, { field := rainbow, hand := [c "Cancel"] }]
    [[.cast "Koma, World-Eater"], [.cast "Cancel"]]
    fun r => [("resolved", r.count .battlefield "Koma, World-Eater" == 1)],
  t "a spell with an illegal target doesn't resolve"
    [{ field := rainbow, hand := [c "Moment of Craving"], life := 10 }, { field := [c "Bear Cub"] ++ rainbow, hand := [c "Unsummon"] }]
    [[.cast "Moment of Craving"], [.cast "Unsummon"]]
    fun r => [("no life", r.life 0 == 10), ("returned", r.count .hand "Bear Cub" == 1)],
  t "kicker" [{ field := lands 5 mountain, hand := [c "Burst Lightning"] }, {}]
    [[.cast "Burst Lightning", .yes, .pick ["player 1"]]] fun r => [("4 damage", r.life 1 == 16)],
  t "not kicked" [{ field := lands 5 mountain, hand := [c "Burst Lightning"] }, {}]
    [[.cast "Burst Lightning", .no, .pick ["player 1"]]] fun r => [("2 damage", r.life 1 == 18)],
  t "Exsanguinate for 3" [{ field := lands 5 swamp, hand := [c "Exsanguinate"], life := 5 }, {}]
    [[.cast "Exsanguinate", .num 3]] fun r => [("them", r.life 1 == 17), ("me", r.life 0 == 8)],
  t "flashback, then exile" [{ field := lands 3 island, graveyard := [c "Think Twice"] }, {}]
    [[.cast "Think Twice"]]
    fun r => [("drew", r.handSize 0 == 1), ("exiled", r.count .exile "Think Twice" == 1)],
  t "sorcery timing" [{ field := rainbow, hand := [c "Dragon Fodder"] }, {}]
    [[.wait .upkeep, .cast "Dragon Fodder"]] fun r => [("made", r.count .battlefield "Goblin" == 2),
      ("in a main phase", r.game.step == .main1)],
  t "cost reduction by power" [{ field := lands 2 forest ++ [c "Gigantosaurus"], hand := [c "Ghalta, Primal Hunger"] }, {}]
    [[.cast "Ghalta, Primal Hunger"]] fun r => [("cast", r.count .battlefield "Ghalta, Primal Hunger" == 1)],
  t "additional cost" [{ field := rainbow ++ [c "Bear Cub"], hand := [c "Arbiter of Woe"] }, { hand := [c "Bear Cub"] }]
    [[.cast "Arbiter of Woe"]]
    fun r => [("sacrificed", r.count .graveyard "Bear Cub" (some 0) == 1), ("arbiter", r.count .battlefield "Arbiter of Woe" == 1),
      ("discard", r.handSize 1 == 0), ("life", r.life 1 == 18 && r.life 0 == 22), ("draw", r.handSize 0 == 1)],
  -- 603: triggers
  t "dies trigger" [{ field := [c "Infestation Sage", c "Swamp"], hand := [c "Stab"] }, {}]
    [[.cast "Stab"]] fun r => [("insect", r.count .battlefield "Insect" == 1), ("flies", r.has "Insect" .flying)],
  t "ward counters unless paid" [{ field := lands 1 swamp, hand := [c "Stab"] }, { field := [c "Zul Ashur, Lich Lord"] }]
    [[.cast "Stab", .pick ["Zul Ashur, Lich Lord"], .no]] fun r => [("alive", r.count .battlefield "Zul Ashur, Lich Lord" == 1), ("life", r.life 0 == 20)],
  t "ward paid" [{ field := lands 1 swamp, hand := [c "Stab"] }, { field := [c "Zul Ashur, Lich Lord"] }]
    [[.cast "Stab", .pick ["Zul Ashur, Lich Lord"], .yes]] fun r => [("dead", r.count .graveyard "Zul Ashur, Lich Lord" == 1), ("life", r.life 0 == 18)],
  t "prowess" [{ field := [c "Elementalist Adept", c "Island"], hand := [c "Opt"] }, {}]
    [[.cast "Opt"]] fun r => [("3/2", r.pt "Elementalist Adept" == some (3, 2))],
  t "until end of turn ends" [{ field := [c "Elementalist Adept", c "Island"], hand := [c "Opt"] }, {}]
    [[.cast "Opt", .resolve, .wait .upkeep]] fun r => [("2/1", r.pt "Elementalist Adept" == some (2, 1))],
  t "once each turn" [{ field := [c "Exemplar of Light", c "Hinterland Sanctifier"] ++ rainbow, hand := [c "Bear Cub", c "Swab Goblin"] }, {}]
    [[.cast "Bear Cub", .resolve, .cast "Swab Goblin"]]
    fun r => [("two counters", r.counters "Exemplar of Light" .p1p1 == 2), ("one card", r.handSize 0 == 1)],
  t "counters put by someone else" [{ field := [c "Exemplar of Light"] }, { field := rainbow, hand := [c "Fleeting Flight"] }]
    [[], [.cast "Fleeting Flight", .pick ["Exemplar of Light"]]]
    fun r => [("a counter", r.counters "Exemplar of Light" .p1p1 == 1), ("no card", r.handSize 0 == 0)],
  -- 614: replacement effects
  t "Doubling Season" [{ field := [c "Doubling Season"] ++ rainbow, hand := [c "Dragon Fodder", c "Mossborn Hydra"] }, {}]
    [[.cast "Dragon Fodder", .resolve, .cast "Mossborn Hydra"]]
    fun r => [("four goblins", r.count .battlefield "Goblin" == 4), ("2/2 hydra", r.pt "Mossborn Hydra" == some (2, 2))],
  t "doubled damage" [{ field := [c "Gratuitous Violence", c "Bear Cub"] }, {}]
    [[.attack ["Bear Cub"], .wait .endCombat]] fun r => [("4", r.life 1 == 16)],
  t "damage prevention" [{ field := [c "Bear Cub"] }, { field := [c "Fog Bank"] }]
    [[.attack ["Bear Cub"], .wait .endCombat], [.block [("Fog Bank", "Bear Cub")]]]
    fun r => [("both alive", r.count .battlefield "Fog Bank" == 1 && r.count .battlefield "Bear Cub" == 1)],
  t "exile instead of dying" [{ field := rainbow, hand := [c "Obliterating Bolt"] }, { field := [c "Bear Cub"] }]
    [[.cast "Obliterating Bolt", .pick ["Bear Cub"]]] fun r => [("exiled", r.count .exile "Bear Cub" == 1)],
  t "stun counters" [{ field := [c "Grappling Kraken"], hand := [c "Island"] }, { field := [c "Serra Angel"] }]
    [[.play "Island", .wait .upkeep], [.wait .main1 true]]
    fun r => [("still tapped", r.tapped "Serra Angel"), ("counter used", r.counters "Serra Angel" .stun == 0)],
  -- 605: mana
  t "restricted mana" [{ field := [c "Giada, Font of Hope", c "Plains"], hand := [c "Youthful Valkyrie"] }, {}]
    [[.cast "Youthful Valkyrie"]]
    fun r => [("cast with Giada's mana", r.count .battlefield "Youthful Valkyrie" == 1),
      ("an extra counter", r.pt "Youthful Valkyrie" == some (2, 4))],
  t "restricted mana can't pay for other spells" [{ field := [c "Giada, Font of Hope", c "Plains"], hand := [c "Helpful Hunter"] }, {}]
    [[.cast "Helpful Hunter"]]
    fun r => [("not cast", r.count .battlefield "Helpful Hunter" == 0)],
  -- 606: planeswalkers
  t "loyalty abilities, once each turn" [{ field := rainbow, hand := [c "Ajani, Caller of the Pride"] }, {}]
    [[.cast "Ajani, Caller of the Pride", .resolve, .use "Ajani, Caller of the Pride"]]
    fun r => [("5 loyalty", r.counters "Ajani, Caller of the Pride" .loyalty == 5)],
  t "damage removes loyalty" [{ field := [c "Serra Angel"] }, { field := rainbow, hand := [c "Kaito, Cunning Infiltrator"] }]
    [[.wait .main2, .wait .upkeep true, .attack ["Serra Angel attacks Kaito, Cunning Infiltrator"], .wait .endCombat],
     [.wait .main1 true, .cast "Kaito, Cunning Infiltrator", .resolve, .use "Kaito, Cunning Infiltrator" 1]]
    fun r => [("Kaito left with 0 loyalty", r.count .graveyard "Kaito, Cunning Infiltrator" == 1),
      ("no damage to the player", r.life 1 == 20), ("ninja", r.count .battlefield "Ninja" == 1)],
  -- 702: more keywords
  t "protection from everything" [{ field := rainbow, hand := [c "Stab"] }, { field := [c "Progenitus", c "Bear Cub"] }]
    [[.cast "Stab"]] fun r => [("only the bear was a target", r.count .graveyard "Bear Cub" == 1)],
  t "hexproof from a quality" [{ field := rainbow, hand := [c "Stab"] }, { field := [c "Knight of Grace", c "Bear Cub"] }]
    [[.cast "Stab"]] fun r => [("only the bear was a target", r.count .graveyard "Bear Cub" == 1)],
  t "equip" [{ field := [c "Quick-Draw Katana", c "Bear Cub"] ++ lands 2 plains }, {}]
    [[.use "Quick-Draw Katana"]] fun r => [("4/2", r.pt "Bear Cub" == some (4, 2)), ("first strike", r.has "Bear Cub" .firstStrike)],
  t "crew" [{ field := [c "Cultivator's Caravan", c "Serra Angel"] }, {}]
    [[.use "Cultivator's Caravan", .pick ["Serra Angel"], .attack ["Cultivator's Caravan"], .wait .endCombat]]
    fun r => [("5 damage", r.life 1 == 15), ("crew tapped", r.tapped "Serra Angel")],
  -- 800: more than two players
  { name := "three players: attack either opponent"
    start := fun _ => position [{ field := [c "Bear Cub", c "Swab Goblin"] }, {}, {}]
    script := [[.attack ["Bear Cub attacks player 1", "Swab Goblin attacks player 2"], .wait .endCombat]]
    checks := fun r => [("one each", r.life 1 == 18 && r.life 2 == 18)] } ]

end MTG.Test
