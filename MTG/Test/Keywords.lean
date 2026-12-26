import MTG.Test.Harness

/-!
# Scenarios for keywords that Foundations doesn't use

The cards here are made up, one per keyword, with as little other text as possible.
-/

namespace MTG.Test
open MTG.Cards

private def g (n : Nat) : List Cost := [.mana [.generic n]]
private def kw (k : KeywordKind) (n : Nat := 0) (cost : List Cost := []) (q : Filter := .any) : Ability :=
  .keyword { kind := k, n, cost, quality := q }
private def cr (name : String) (mv : Nat) (p t : Int) (as : List Ability := [])
    (ts : List CreatureType := [.human]) : Card :=
  creature name [.generic mv] { types := [.creature], subtypes := ts.map .creature } p t as
private def sorcery (name : String) (mv : Nat) (as : List Ability) : Card :=
  card name [.generic mv] { types := [.sorcery] } as
private def instant (name : String) (mv : Nat) (as : List Ability) : Card :=
  card name [.generic mv] { types := [.instant] } as
private def wastes (n : Nat) : List Card := List.replicate n forest
private def burn (n : Amount) : Ability := spell (damageEach .opponents n)
private def bolt (name := "Bolt") (n := 3) : Card := instant name 1 [spell (damageAny n) [anyTarget]]
private def kill : Card := instant "Kill" 1 [spell (.destroy T) [tgt .creature]]
/-- A creature that does something for {1}. -/
private def doer (name : String) (e : Effect) (ts : List TargetSpec := []) (p t : Int := 2) : Card :=
  cr name 1 p t [act (g 1) e ts]

private def spellFace (name : String) (mv : Nat) (as : List Ability) : Face :=
  { name, manaCost := some [.generic mv], line := { types := [.sorcery] }, abilities := as }
private def duskDawn : Card :=
  { front := spellFace "Dusk" 1 [burn 1]
    back := some (spellFace "Dawn" 2 [kw .aftermath, spell (.gainLife .you 5)])
    layout := .split }
private def machine (name : String) (cost : Option ManaCost) (types : List CardType) (pt : Option Int)
    (as : List Ability := []) : Face :=
  { name, manaCost := cost, line := { types }, power := pt, toughness := pt, abilities := as }
private def kit : Card :=
  { front := machine "Kit" (some [.generic 1]) [.artifact] none [kw .craft 1 (g 2) (.type .artifact)]
    back := some (machine "Golem" none [.artifact, .creature] (some 6)), layout := .transforming }
private def robot : Card :=
  { front := machine "Robot" (some [.generic 6]) [.artifact, .creature] (some 6)
      [kw .moreThanMeetsTheEye 0 (g 1)]
    back := some (machine "Truck" none [.artifact] none), layout := .transforming }
private def mech : Card :=
  { front := machine "Mech" (some [.generic 7]) [.artifact, .creature] (some 7) [.trample]
    back := some (machine "Mech" (some [.generic 1, .colored .green]) [.artifact, .creature] (some 2)
      [.trample])
    layout := .prototype }

private def k (name : String) (sides : List Side) (script : List (List Say))
    (checks : Result → List (String × Bool)) (unfinished := false) : Test :=
  { name, start := fun _ => position sides, script, checks, unfinished }

private def has (r : Result) (z : ZoneKind) (n : String) (p : Option PlayerId := none) : Bool :=
  r.count z n p ≥ 1

/-- Keywords on spells. -/
def spellKeywordTests : List Test := [
  k "without split second one can respond"
    [{ field := wastes 1, hand := [sorcery "Doom" 1 [burn 3]] },
     { field := wastes 1, hand := [instant "Heal" 1 [spell (.gainLife .you 5)]], life := 3 }]
    [[.cast "Doom"], [.cast "Heal"]] fun r => [("alive", r.life 1 == 5)],
  k "split second"
    [{ field := wastes 1, hand := [sorcery "Doom" 1 [kw .splitSecond, burn 3]] },
     { field := wastes 1, hand := [instant "Heal" 1 [spell (.gainLife .you 5)]], life := 3 }]
    [[.cast "Doom"], [.cast "Heal"]] (fun r => [("won", r.won 0)]) (unfinished := true),
  k "madness"
    [{ field := cr "Outlet" 1 1 1 [act [.discard 1 .any] (.gainLife .you 1)] :: wastes 2
       hand := [instant "Rage" 4 [kw .madness 0 (g 2), burn 3]] }, {}]
    [[.use "Outlet", .pick ["Rage"], .pick ["Rage"]]]
    fun r => [("cast", r.life 1 == 17), ("in graveyard", has r .graveyard "Rage"), ("life", r.life 0 == 21)],
  k "madness declined"
    [{ field := cr "Outlet" 1 1 1 [act [.discard 1 .any] (.gainLife .you 1)] :: wastes 2
       hand := [instant "Rage" 4 [kw .madness 0 (g 2), burn 3]] }, {}]
    [[.use "Outlet", .pick ["Rage"], .pick []]]
    fun r => [("not cast", r.life 1 == 20), ("in graveyard", has r .graveyard "Rage")],
  k "cascade"
    [{ field := wastes 3, hand := [cr "Falls" 3 3 3 [kw .cascade]], library := [forest, cr "Big" 3 5 5, bolt] }, {}]
    [[.cast "Falls", .yes, .pick ["player 1"]]]
    fun r => [("cast free", r.life 1 == 17), ("nothing exiled", r.game.exile.isEmpty),
      ("bottom", (r.game.player 0).library.length == 19), ("itself", has r .battlefield "Falls")],
  k "discover puts the card into hand if it isn't cast"
    [{ field := doer "Finder" (Act.discover 3) :: wastes 1, library := [forest, cr "Big" 3 5 5] }, {}]
    [[.use "Finder", .no]] fun r => [("hand", has r .hand "Big"), ("library", (r.game.player 0).library.length == 19)],
  k "suspend"
    [{ field := wastes 1, hand := [cr "Later" 6 4 4 [kw .suspend 1 (g 1)]] }, {}]
    [[.aside "Later", .wait .upkeep true, .pick ["Later"], .attack ["Later"], .wait .endCombat]]
    fun r => [("haste", r.life 1 == 16), ("turn", r.game.turn == 7)],
  k "foretell"
    [{ field := wastes 2, hand := [instant "Vision" 5 [kw .foretell 0 (g 1), burn 3]] }, {}]
    [[.aside "Vision", .wait .upkeep true, .cast "Vision"]] fun r => [("later turn", r.game.turn ≥ 6), ("cast", r.life 1 == 17)],
  k "plot"
    [{ field := wastes 2, hand := [instant "Plan" 5 [kw .plot 0 (g 2), burn 3]] }, {}]
    [[.aside "Plan", .cast "Plan"]]
    fun r => [("own later turn", r.game.turn == 7), ("main phase", r.game.step == .main1), ("cast", r.life 1 == 17)],
  k "rebound"
    [{ field := wastes 1, hand := [sorcery "Echoes" 1 [kw .rebound, burn 2]] }, {}]
    [[.cast "Echoes", .wait .upkeep true, .pick ["Echoes"]]]
    fun r => [("twice", r.life 1 == 16), ("graveyard", has r .graveyard "Echoes")],
  k "miracle"
    [{ field := cr "Seer" 1 1 1 [act [.tap] (.draw .you 1)] :: wastes 1
       library := [sorcery "Wonder" 7 [kw .miracle 0 (g 1), burn 5]] }, {}]
    [[.use "Seer", .yes, .pick ["Wonder"]]] fun r => [("cast", r.life 1 == 15)],
  k "storm, gravestorm and replicate copy the right number of times"
    [{ field := cr "Fodder" 0 1 1 [act [.sacrificeSelf] .skip] :: wastes 6
       hand := [bolt "First" 1, sorcery "Grave" 1 [kw .gravestorm, burn 1],
                sorcery "Many" 1 [kw .replicate 0 (g 1), burn 1]] }, {}]
    [[.use "Fodder", .resolve, .cast "First", .pick ["player 1"], .resolve, .cast "Grave", .resolve,
      .cast "Many", .num 2]]
    fun r => [("damage", r.life 1 == 20 - 1 - 2 - 3)],
  k "demonstrate"
    [{ field := wastes 1, hand := [sorcery "Show" 1 [kw .demonstrate, spell (.gainLife .you 2)]] }, {}]
    [[.cast "Show", .yes]] fun r => [("me", r.life 0 == 24), ("them", r.life 1 == 22)],
  k "escalate"
    [{ field := wastes 3, hand := [sorcery "Both" 1 [kw .escalate 0 (g 2),
        spellModes [mode (damageEach .opponents 3), mode (.gainLife .you 3)] 1 2]] }, {}]
    [[.cast "Both", .pick ["mode 0", "mode 1"]]]
    fun r => [("damage", r.life 1 == 17), ("life", r.life 0 == 23),
      ("paid three", (r.named .battlefield "Forest").all fun o => (r.game.obj o).tapped)],
  k "emerge"
    [{ field := cr "Egg" 3 0 4 :: wastes 2, hand := [cr "Moth" 9 5 5 [kw .emerge 0 (g 5)]] }, {}]
    [[.cast "Moth" 1]] fun r => [("in play", has r .battlefield "Moth"), ("egg gone", has r .graveyard "Egg")],
  k "offering: colors reduce matching colors, and it's an instant"
    [{ field := creature "Old Snake" [.generic 1, .colored .green, .colored .green]
          { types := [.creature], subtypes := [.creature .snake] } 1 1 :: wastes 2
       hand := [creature "Patron" [.generic 3, .colored .green, .colored .green]
          { types := [.creature], subtypes := [.creature .spirit] } 5 5
          [kw .offering 0 [] (.subtype (.creature .snake))]] }, {}]
    [[.wait .endStep, .cast "Patron" 1]]
    fun r => [("in play", has r .battlefield "Patron"), ("snake gone", has r .graveyard "Old Snake")],
  k "overload" [{ field := wastes 3, hand := [instant "Zap" 1 (Ability.altText .overload (g 3)
        (mode (.destroy T) [tgt (.creature &&& .theirs)]) (mode (.destroy (field (.creature &&& .theirs)))))] },
      { field := [cr "A" 1 1 1, cr "B" 1 1 1 [.hexproof]] }]
    [[.cast "Zap" 1]] fun r => [("all", !has r .battlefield "A" && !has r .battlefield "B")],
  k "a spell with overload cast normally"
    [{ field := wastes 3, hand := [instant "Zap" 1 (Ability.altText .overload (g 3)
        (mode (.destroy T) [tgt (.creature &&& .theirs)]) (mode (.destroy (field (.creature &&& .theirs)))))] },
      { field := [cr "A" 1 1 1, cr "B" 1 1 1] }]
    [[.cast "Zap", .pick ["A"]]] fun r => [("one", !has r .battlefield "A" && has r .battlefield "B")],
  k "surge" [{ field := wastes 2, hand := [bolt, sorcery "Wave" 6 [kw .surge 0 (g 1), burn 4]] }, {}]
    [[.cast "Bolt", .pick ["player 1"], .resolve, .cast "Wave" 1]] fun r => [("cast", r.life 1 == 13)],
  k "aftermath"
    [{ field := wastes 3, hand := [duskDawn] }, {}]
    [[.cast "Dusk", .resolve, .cast "Dusk"]]
    fun r => [("first", r.life 1 == 19), ("second", r.life 0 == 25), ("exiled", r.game.exile.length == 1)],
  k "cipher"
    [{ field := cr "Thief" 1 1 1 :: wastes 1, hand := [sorcery "Code" 1 [kw .cipher, spell (.draw .you 1)]] }, {}]
    [[.cast "Code", .pick ["Thief"], .attack ["Thief"], .yes, .wait .endCombat]]
    fun r => [("drew twice", r.handSize 0 == 2), ("still encoded", has r .exile "Code"),
      ("hit", r.life 1 == 19)],
  k "epic"
    [{ field := wastes 1, hand := [sorcery "Forever" 1 [kw .epic, burn 2], bolt] }, {}]
    [[.cast "Forever", .wait .draw true, .cast "Bolt"]]
    (fun r => [("copied", r.life 1 ≤ 16), ("no more spells", has r .hand "Bolt")]) (unfinished := true),
  k "paradigm"
    [{ field := wastes 1, hand := [sorcery "Lesson" 1 [kw .paradigm, burn 2]] }, {}]
    [[.cast "Lesson", .wait .upkeep true, .yes, .wait .main2 true]]
    fun r => [("again", r.life 1 == 16), ("one card in exile", r.count .exile "Lesson" == 1)],
  k "gift" [{ field := wastes 1, hand := [sorcery "Present" 1 (Ability.giftSpell Ability.giftCard
        (.ite (.paid "gift") (.draw .you 2) (.draw .you 1)))] }, {}]
    [[.cast "Present", .yes]] fun r => [("me", r.handSize 0 == 2), ("them", r.handSize 1 == 1)],
  k "ripple"
    [{ field := wastes 1, hand := [sorcery "Surge" 1 [kw .ripple 4, burn 1]]
       library := [forest, sorcery "Surge" 1 [kw .ripple 4, burn 1]] }, {}]
    [[.cast "Surge", .yes, .pick ["Surge"]]]
    fun r => [("twice", r.life 1 == 18), ("rest on the bottom", (r.game.player 0).library.length == 19)],
  k "collect evidence as an additional cost"
    [{ field := wastes 1, graveyard := [cr "Old" 4 1 1, cr "Older" 3 1 1]
       hand := [sorcery "Proof" 1 [.static (.additionalCost [.collectEvidence 6]) .always [.stack], burn 4]] }, {}]
    [[.cast "Proof", .pick ["Old", "Older"]]]
    fun r => [("cast", r.life 1 == 16), ("exiled", r.game.exile.length == 2)],
  k "waterbend"
    [{ field := [cr "Helper" 1 1 1, cr "Helper" 1 1 1, forest]
       hand := [sorcery "Wave" 0 [.static (.additionalCost [.waterbend 3]) .always [.stack], burn 4]] }, {}]
    [[.cast "Wave", .pick ["Helper", "Helper"]]] fun r => [("cast", r.life 1 == 16)] ]

/-- Keywords on permanents. -/
def permanentKeywordTests : List Test := [
  k "echo not paid" [{ field := wastes 2, hand := [cr "Avalanche" 2 4 4 [kw .echo 0 (g 2)]] }, {}]
    [[.cast "Avalanche", .wait .upkeep true, .no, .wait .main1 true]]
    fun r => [("gone", has r .graveyard "Avalanche")],
  k "echo paid once" [{ field := wastes 2, hand := [cr "Avalanche" 2 4 4 [kw .echo 0 (g 2)]] }, {}]
    [[.cast "Avalanche", .wait .upkeep true, .yes, .wait .endStep true, .wait .upkeep true, .wait .main1 true]]
    fun r => [("stays", has r .battlefield "Avalanche"), ("third turn", r.game.turn == 9)],
  k "ninjutsu"
    [{ field := cr "Bear" 1 2 2 :: wastes 1, hand := [cr "Ninja" 4 3 3 [kw .ninjutsu 0 (g 1)]] }, {}]
    [[.attack ["Bear"], .wait .declareBlockers, .use "Ninja", .wait .endCombat]]
    fun r => [("damage", r.life 1 == 17), ("returned", has r .hand "Bear"), ("tapped", r.tapped "Ninja")],
  k "ninjutsu needs an unblocked attacker"
    [{ field := cr "Bear" 1 2 2 :: wastes 1, hand := [cr "Ninja" 4 3 3 [kw .ninjutsu 0 (g 1)]] },
     { field := [cr "Wall" 1 0 5] }]
    [[.attack ["Bear"], .wait .declareBlockers, .use "Ninja"], [.block [("Wall", "Bear")]]]
    (fun r => [("in hand", has r .hand "Ninja")]) (unfinished := true),
  k "sneak"
    [{ field := cr "Bear" 1 2 2 :: wastes 1, hand := [cr "Turtle" 4 4 4 [kw .sneak 0 (g 1)]] }, {}]
    [[.attack ["Bear"], .wait .declareBlockers, .cast "Turtle" 1, .wait .endCombat]]
    fun r => [("damage", r.life 1 == 16), ("returned", has r .hand "Bear")],
  k "devour"
    [{ field := cr "Food" 1 1 1 :: cr "Food" 1 1 1 :: wastes 1, hand := [cr "Maw" 1 1 1 [kw .devour 2]] }, {}]
    [[.cast "Maw", .pick ["Food", "Food"]]]
    fun r => [("size", r.pt "Maw" == some (5, 5)), ("eaten", r.count .graveyard "Food" == 2)],
  k "amplify"
    [{ field := wastes 1, hand := [cr "Chief" 1 1 1 [kw .amplify 2] [.goblin], cr "Kin" 1 1 1 [] [.goblin],
        cr "Stranger" 1 1 1 [] [.elf]] }, {}]
    [[.cast "Chief", .pick ["Kin"]]] fun r => [("size", r.pt "Chief" == some (3, 3))],
  k "tribute paid"
    [{ field := wastes 1, hand := [cr "Oracle" 1 2 2 [kw .tribute 3,
        etb (damageEach .opponents 4) (cond := ~~~(.designated "tribute paid"))]] }, {}]
    [[.cast "Oracle"], [.yes]] fun r => [("size", r.pt "Oracle" == some (5, 5)), ("life", r.life 1 == 20)],
  k "tribute not paid"
    [{ field := wastes 1, hand := [cr "Oracle" 1 2 2 [kw .tribute 3,
        etb (damageEach .opponents 4) (cond := ~~~(.designated "tribute paid"))]] }, {}]
    [[.cast "Oracle"], [.no]] fun r => [("size", r.pt "Oracle" == some (2, 2)), ("life", r.life 1 == 16)],
  k "bestow: an Aura, then a creature again"
    [{ field := cr "Bear" 1 2 2 :: wastes 4, hand := [creature "Nymph" [.generic 1]
        { types := [.enchantment, .creature], subtypes := [.creature .nymph] } 3 3
        [kw .bestow 0 (g 2), attachedGets 3 3], kill] }, {}]
    [[.cast "Nymph" 1, .pick ["Bear"], .resolve, .cast "Kill", .pick ["Bear"]]]
    fun r => [("bear died", has r .graveyard "Bear"), ("creature", r.pt "Nymph" == some (3, 3)),
      ("type", (r.named .battlefield "Nymph").all fun o => (r.game.env.chars o).isCreature)],
  k "bestow pumps the creature"
    [{ field := cr "Bear" 1 2 2 :: wastes 2, hand := [creature "Nymph" [.generic 1]
        { types := [.enchantment, .creature], subtypes := [.creature .nymph] } 3 3
        [kw .bestow 0 (g 2), attachedGets 3 3]] }, {}]
    [[.cast "Nymph" 1, .pick ["Bear"]]]
    fun r => [("bear", r.pt "Bear" == some (5, 5)),
      ("not a creature", (r.named .battlefield "Nymph").all fun o => !(r.game.env.chars o).isCreature)],
  { name := "myriad", start := fun _ => position [{ field := [cr "Hydra" 3 3 3 [kw .myriad]] }, {}, {}]
    script := [[.attack ["Hydra attacks player 1"], .yes, .wait .main2]]
    checks := fun r => [("first", r.life 1 == 17), ("second", r.life 2 == 17),
      ("copy gone", r.count .battlefield "Hydra" == 1)] },
  k "encore"
    [{ field := wastes 2, graveyard := [cr "Ghost" 3 2 2 [kw .encore 0 (g 2)]] }, {}]
    [[.use "Ghost", .resolve, .attack ["Ghost"], .wait .cleanup]]
    fun r => [("hit", r.life 1 == 18), ("sacrificed", !has r .battlefield "Ghost"), ("card exiled", has r .exile "Ghost")],
  k "provoke"
    [{ field := [cr "Bully" 3 3 3 [kw .provoke]] }, { field := [cr "Bear" 1 2 2] }]
    [[.attack ["Bully"], .pick ["Bear"], .yes, .wait .endCombat]]
    fun r => [("blocked", has r .graveyard "Bear"), ("life", r.life 1 == 20)],
  k "frenzy, dethrone, absorb"
    [{ field := [cr "Wild" 3 1 1 [kw .frenzy 3, kw .dethrone]], life := 10 }, {}]
    [[.attack ["Wild"], .wait .endCombat]] fun r => [("damage", r.life 1 == 15), ("counter", r.counters "Wild" .p1p1 == 1)],
  k "absorb"
    [{ field := wastes 1, hand := [bolt] }, { field := [cr "Sliver" 3 1 2 [kw .absorb 2]] }]
    [[.cast "Bolt", .pick ["Sliver"]]] fun r => [("alive", has r .battlefield "Sliver")],
  k "enlist"
    [{ field := [cr "Captain" 2 1 1 [kw .enlist], cr "Recruit" 1 3 3] }, {}]
    [[.attack ["Captain"], .yes, .pick ["Recruit"], .wait .endCombat]]
    fun r => [("damage", r.life 1 == 16), ("tapped", r.tapped "Recruit")],
  k "exert"
    [{ field := [cr "Runner" 2 2 2 [.static (.mayAsAttacks "exert" [.exertSelf] (Body.of (.draw .you 1)))]] }, {}]
    [[.attack ["Runner"], .yes, .wait .endStep true, .wait .main1 true]]
    fun r => [("hit", r.life 1 == 18), ("drew", r.handSize 0 == 2), ("still tapped", r.tapped "Runner")],
  k "exert lasts one untap step"
    [{ field := [cr "Runner" 2 2 2 [.static (.mayAsAttacks "exert" [.exertSelf] (Body.of (.draw .you 1)))]] }, {}]
    [[.attack ["Runner"], .yes, .wait .endStep true, .wait .main1 true, .wait .endStep true, .wait .main1 true]]
    fun r => [("untapped", !r.tapped "Runner"), ("turn", r.game.turn == 9)],
  k "boast only after attacking, once"
    [{ field := cr "Skald" 2 2 2 [.boast { cost := g 1, body := Body.of (.gainLife .you 2) }] :: wastes 3 }, {}]
    [[.use "Skald", .use "Skald"]] (fun r => [("no", r.life 0 == 20)]) (unfinished := true),
  k "boast" [{ field := cr "Skald" 2 2 2 [.boast { cost := g 1, body := Body.of (.gainLife .you 2) }] :: wastes 3 }, {}]
    [[.attack ["Skald"], .use "Skald", .wait .main2]] fun r => [("yes", r.life 0 == 22)],
  k "exhaust" [{ field := cr "Engine" 2 2 2 [.exhaust { cost := g 1, body := Body.of (grow me 2) }] :: wastes 4 }, {}]
    [[.use "Engine", .resolve, .use "Engine"]]
    (fun r => [("once", r.pt "Engine" == some (4, 4))]) (unfinished := true),
  k "power-up is cheaper the turn it enters"
    [{ field := wastes 3, hand := [cr "Hero" 2 2 2 [.powerUp { cost := g 3, body := Body.of (grow me 3) }]] }, {}]
    [[.cast "Hero", .resolve, .use "Hero"]] fun r => [("size", r.pt "Hero" == some (5, 5))],
  k "start your engines! and max speed"
    [{ field := cr "Racer" 2 1 1 [kw .startYourEngines, .maxSpeed [kw .flying]] :: wastes 8
       hand := [bolt "Ping" 1, bolt "Ping" 1] }, {}]
    [[.cast "Ping", .pick ["player 1"], .resolve, .cast "Ping", .pick ["player 1"], .resolve,
      .attack ["Racer"], .wait .endStep true, .attack ["Racer"], .wait .endStep true, .attack ["Racer"],
      .wait .endStep true]]
    fun r => [("speed", getCount (r.game.player 0).counters (.named "speed") == 4),
      ("flying", r.has "Racer" .flying), ("life", r.life 1 == 15)],
  k "champion"
    [{ field := cr "Page" 1 1 1 :: wastes 3, hand := [cr "Knight" 2 4 4 [kw .champion 0 [] .creature], kill] }, {}]
    [[.cast "Knight", .pick ["Page"], .resolve, .cast "Kill", .pick ["Knight"]]]
    fun r => [("page is back", has r .battlefield "Page"), ("knight died", has r .graveyard "Knight")],
  k "champion nothing" [{ field := wastes 3, hand := [cr "Knight" 2 4 4 [kw .champion 0 [] .creature]] }, {}]
    [[.cast "Knight"]] fun r => [("sacrificed", has r .graveyard "Knight")],
  k "hideaway"
    [{ field := wastes 1, hand := [cr "Nest" 1 1 1 [kw .hideaway 4,
        act [.tap] (.castFree (.ref .linked) 1), kw .haste]], library := [forest, sorcery "Secret" 9 [burn 6]] }, {}]
    [[.cast "Nest", .pick ["Secret"], .resolve, .use "Nest", .pick ["Secret"]]]
    fun r => [("cast", r.life 1 == 14), ("library", (r.game.player 0).library.length == 19)],
  k "transfigure"
    [{ field := cr "Larva" 4 1 1 [kw .transfigure 0 (g 1)] :: wastes 1, library := [cr "Moth" 4 5 5] }, {}]
    [[.use "Larva", .pick ["Moth"]]] fun r => [("found", has r .battlefield "Moth")],
  k "recover"
    [{ field := cr "Bear" 1 2 2 :: wastes 2, hand := [kill], graveyard := [sorcery "Relic" 1 [kw .recover 0 (g 1), burn 1]] }, {}]
    [[.cast "Kill", .pick ["Bear"], .yes]] fun r => [("back", has r .hand "Relic")],
  k "craft"
    [{ field := kit ::
        card "Part" [.generic 1] { types := [.artifact] } :: wastes 2 }, {}]
    [[.use "Kit", .pick ["Part"]]] fun r => [("back face", r.pt "Golem" == some (6, 6)), ("used", has r .exile "Part")],
  k "more than meets the eye"
    [{ field := wastes 1, hand := [robot] }, {}]
    [[.cast "Robot" 1]] fun r => [("converted", has r .battlefield "Truck")],
  k "prototype"
    [{ field := wastes 2, hand := [mech] }, {}]
    [[.cast "Mech" 1]] fun r => [("small", r.pt "Mech" == some (2, 2)),
      ("green", (r.named .battlefield "Mech").all fun o => (r.game.env.chars o).colors == [.green])],
  k "compleated"
    [{ field := wastes 2, hand := [planeswalker "Tamiyo" [.generic 2, .phyrexian .blue]
        { types := [.planeswalker] } 5 [kw .compleated]] }, {}]
    [[.cast "Tamiyo"]]
    fun r => [("loyalty", r.counters "Tamiyo" .loyalty == 3), ("life", r.life 0 == 18)],
  k "level up"
    [{ field := cr "Student" 1 1 1 [kw .levelUp 0 (g 1), .level 1 (some 2) 3 3, .level 3 none 6 6 [.flying]] :: wastes 3 }, {}]
    [[.use "Student", .resolve]] fun r => [("level 1", r.pt "Student" == some (3, 3)), ("no", !r.has "Student" .flying)],
  k "level symbols at the top"
    [{ field := cr "Student" 1 1 1 [kw .levelUp 0 (g 1), .level 1 (some 2) 3 3, .level 3 none 6 6 [.flying]] :: wastes 3 }, {}]
    [[.use "Student", .resolve, .use "Student", .resolve, .use "Student", .resolve]]
    fun r => [("level 3", r.pt "Student" == some (6, 6)), ("flying", r.has "Student" .flying)],
  k "class levels come in order"
    [{ field := card "Wizard Class" [.generic 1] { types := [.enchantment] }
        (Ability.classLevel 2 (g 1) [etb .skip, teamGets .mine 1 1] ++ Ability.classLevel 3 (g 1) [teamGets .mine 2 2]) ::
        cr "Bear" 1 2 2 :: wastes 3 }, {}]
    [[.use "Wizard Class", .resolve, .use "Wizard Class", .resolve]] fun r => [("both", r.pt "Bear" == some (5, 5))],
  k "case"
    [{ field := [card "Case" [.generic 1] { types := [.enchantment] }
        [.toSolve (youControl .creature), .solved (teamGets .mine 1 1)], cr "Bear" 1 2 2] }, {}]
    [[.wait .cleanup, .wait .main1 true]] fun r => [("solved", r.pt "Bear" == some (3, 3))],
  k "haunt"
    [{ field := cr "Spook" 1 1 1 (Ability.haunt (damageEach .opponents 2)) :: cr "Bear" 1 2 2 :: wastes 2
       hand := [kill, kill] }, {}]
    [[.cast "Kill", .pick ["Spook"], .pick ["Bear"], .resolve, .cast "Kill", .pick ["Bear"]]]
    fun r => [("haunted", r.life 1 == 18), ("exiled", has r .exile "Spook")],
  k "backup"
    [{ field := cr "Bear" 1 2 2 :: wastes 1, hand := [cr "Friend" 1 1 1 (Ability.backup 1 [.flying])] }, {}]
    [[.cast "Friend", .pick ["Bear"]]] fun r => [("counter", r.pt "Bear" == some (3, 3)), ("flying", r.has "Bear" .flying)],
  k "disguise has ward, and is turned face up"
    [{ field := wastes 5, hand := [cr "Spy" 5 4 4 [kw .disguise 0 (g 2)]] }, {}]
    [[.cast "Spy" 1, .resolve]]
    fun r => [("ward", (r.named .battlefield "").any fun o => (r.game.env.chars o).hasKeyword .ward)],
  k "megamorph" [{ field := wastes 5, hand := [cr "Dragon" 5 4 4 [kw .morph 1 (g 2)]] }, {}]
    [[.cast "Dragon" 1, .resolve, .faceUp "Dragon"]] fun r => [("counter", r.pt "Dragon" == some (5, 5))],
  k "squad and offspring"
    [{ field := wastes 5, hand := [cr "Pack" 1 2 2 [kw .squad 0 (g 1)], cr "Cat" 1 3 3 [kw .offspring 0 (g 1)]] }, {}]
    [[.cast "Pack", .num 2, .resolve, .cast "Cat", .yes]]
    fun r => [("three", r.count .battlefield "Pack" == 3), ("two", r.count .battlefield "Cat" == 2)],
  k "forecast"
    [{ field := wastes 1, hand := [cr "Herald" 4 1 1 [.forecast (g 1) (damageEach .opponents 2)]] }, {}]
    [[.use "Herald"]] fun r => [("upkeep", r.game.step == .upkeep && r.game.turn == 7), ("damage", r.life 1 == 18),
      ("in hand", has r .hand "Herald")],
  k "enduring story" [{ field := [cr "Legend" 1 1 1 [kw .storied], card "A" [] { types := [.artifact] },
        card "B" [] { types := [.artifact] }, card "C" [] { types := [.artifact] }] }, {}] [[.wait .main2]]
    fun r => [("story", (r.game.player 0).designations.contains "enduring story")] ]

/-- Keyword actions. -/
def actionTests : List Test := [
  k "manifest and turn face up"
    [{ field := doer "Seer" (Act.manifestTop 1) :: wastes 3, library := [cr "Beast" 2 5 5] }, {}]
    [[.use "Seer", .resolve, .faceUp "Beast"]] fun r => [("up", r.pt "Beast" == some (5, 5))],
  k "a manifested noncreature can't be turned face up"
    [{ field := doer "Seer" (Act.manifestTop 1) :: wastes 3, library := [bolt] }, {}]
    [[.use "Seer", .resolve, .faceUp "Bolt"]] (fun r => [("2/2", r.pt "" == some (2, 2))]) (unfinished := true),
  k "cloak" [{ field := doer "Seer" (Act.cloakTop 1) :: wastes 1, library := [bolt] }, {}] [[.use "Seer"]]
    fun r => [("ward", r.has "" .ward)],
  k "manifest dread" [{ field := doer "Seer" Act.manifestDread :: wastes 1, library := [cr "Beast" 2 5 5, bolt] }, {}]
    [[.use "Seer", .pick ["Beast"]]] fun r => [("one", r.pt "" == some (2, 2)), ("other", has r .graveyard "Bolt")],
  k "explore finds a land" [{ field := doer "Scout" (Act.explore .self) :: wastes 1, library := [island] }, {}]
    [[.use "Scout"]] fun r => [("hand", has r .hand "Island"), ("no counter", r.pt "Scout" == some (2, 2))],
  k "explore finds a nonland" [{ field := doer "Scout" (Act.explore .self) :: wastes 1, library := [bolt] }, {}]
    [[.use "Scout", .yes]] fun r => [("graveyard", has r .graveyard "Bolt"), ("counter", r.pt "Scout" == some (3, 3))],
  k "connive" [{ field := doer "Crook" (Act.connive .self 2) :: wastes 1, library := [bolt, island] }, {}]
    [[.use "Crook"]] fun r => [("one nonland", r.pt "Crook" == some (3, 3)), ("empty", r.handSize 0 == 0)],
  k "amass twice uses one Army"
    [{ field := doer "Orc" (Act.amass .orc 2) :: wastes 2 }, {}] [[.use "Orc", .resolve, .use "Orc"]]
    fun r => [("army", ((r.game.battlefield.filter fun o =>
      (r.game.env.chars o).hasSubtype (.creature .army)).map fun o => (r.game.env.chars o).power) == [some 4])],
  k "incubate and transform"
    [{ field := doer "Pod" (Act.incubate 3) :: wastes 3 }, {}] [[.use "Pod", .resolve, .use "Incubator"]]
    fun r => [("size", r.pt "Phyrexian Token" == some (3, 3))],
  k "monstrosity happens once"
    [{ field := doer "Giant" (Act.monstrosity 3) :: wastes 2 }, {}] [[.use "Giant", .resolve, .use "Giant"]]
    fun r => [("size", r.pt "Giant" == some (5, 5))],
  k "adapt" [{ field := doer "Frog" (Act.adapt 1) :: wastes 2 }, {}] [[.use "Frog", .resolve, .use "Frog"]]
    fun r => [("size", r.pt "Frog" == some (3, 3))],
  k "bolster" [{ field := doer "Khan" (Act.bolster 2) :: cr "Small" 1 1 1 :: wastes 1 }, {}] [[.use "Khan"]]
    fun r => [("smallest", r.pt "Small" == some (3, 3))],
  k "support" [{ field := cr "Ally" 1 1 1 :: cr "Lead" 1 1 1 [act (g 1) Act.support [Act.supportTargets 2 true]] :: wastes 1 }, {}]
    [[.use "Lead", .pick ["Ally"]]] fun r => [("other", r.pt "Ally" == some (2, 2)), ("not itself", r.pt "Lead" == some (1, 1))],
  k "populate" [{ field := doer "Priest" (make 1 (tok "Wurm" [.green] [.wurm] 5 5) >> Act.populate) :: wastes 1 }, {}]
    [[.use "Priest"]] fun r => [("two", r.count .battlefield "Wurm" == 2)],
  k "investigate" [{ field := doer "Sleuth" (Act.investigate 1) :: wastes 3 }, {}] [[.use "Sleuth", .resolve, .use "Clue"]]
    fun r => [("drew", r.handSize 0 == 1)],
  k "detain"
    [{ field := doer "Judge" (Act.detain T) [tgt .enemy] :: wastes 1 }, { field := [cr "Bear" 1 2 2] }]
    [[.use "Judge", .pick ["Bear"], .wait .main1 true], [.attack ["Bear"]]]
    (fun r => [("no attack", r.life 0 == 20)]) (unfinished := true),
  k "goad"
    [{ field := doer "Jester" (.goad T) [tgt .enemy] :: wastes 1 }, { field := [cr "Bear" 1 2 2] }]
    [[.use "Jester", .pick ["Bear"], .wait .upkeep true]] fun r => [("forced", r.life 0 == 18)],
  k "suspect"
    [{ field := doer "Cop" (Act.suspect T) [tgt .enemy] :: wastes 1 }, { field := [cr "Bear" 1 2 2] }]
    [[.use "Cop", .pick ["Bear"], .resolve, .attack ["Cop"], .wait .endCombat], [.block [("Bear", "Cop")]]]
    (fun r => [("menace", r.has "Bear" .menace), ("no block", r.life 1 == 18)]) (unfinished := true),
  k "the Ring tempts you twice"
    [{ field := doer "Frodo" Act.ringTempts :: wastes 2, library := [bolt] }, { field := [cr "Big" 5 5 5] }]
    [[.use "Frodo", .resolve, .use "Frodo", .resolve, .attack ["Frodo"], .wait .endCombat],
     [.block [("Big", "Frodo")]]]
    (fun r => [("legendary", (r.named .battlefield "Frodo").all fun o => (r.game.env.chars o).isLegendary),
      ("unblockable by greater power", r.life 1 == 18), ("looted", has r .graveyard "Bolt"),
      ("one emblem", r.game.command.length == 1)]) (unfinished := true),
  k "airbend"
    [{ field := doer "Aang" (Act.airbend T) [tgt .enemy] :: wastes 1 }, { field := cr "Bear" 5 2 2 :: wastes 2 }]
    [[.use "Aang", .pick ["Bear"], .resolve], [.cast "Bear"]] fun r => [("recast for 2", has r .battlefield "Bear" (some 1))],
  k "earthbend"
    [{ field := doer "Toph" (Act.earthbend 2) [Act.earthbendTarget] :: island :: wastes 2, hand := [kill] }, {}]
    [[.use "Toph", .pick ["Island"], .resolve, .cast "Kill", .pick ["Island"]]]
    fun r => [("back, tapped", r.tapped "Island"), ("only a land", r.pt "Island" == none)],
  k "earthbend makes a creature with haste"
    [{ field := doer "Toph" (Act.earthbend 2) [Act.earthbendTarget] :: island :: wastes 2 }, {}]
    [[.use "Toph", .pick ["Island"], .resolve, .attack ["Island"], .wait .endCombat]] fun r => [("hit", r.life 1 == 18)],
  k "vote"
    [{ field := doer "Senator" (.vote "grace" (.gainLife .you 5) "doom" (.loseLife .each 2)) :: wastes 1 }, {}]
    [[.use "Senator", .pick ["grace"]], [.pick ["doom"]]] fun r => [("a tie", r.life 0 == 18 && r.life 1 == 18)],
  k "clash" [{ field := doer "Duelist" (.clash (.draw .you 1)) :: wastes 1, library := [cr "Big" 7 1 1] }, { library := [bolt] }]
    [[.use "Duelist"]] fun r => [("won", has r .hand "Big")],
  k "endure" [{ field := doer "Tree" (Act.endure .self 2) :: wastes 2 }, {}]
    [[.use "Tree", .pick ["create a Spirit"], .resolve, .use "Tree", .pick ["put counters on it"]]]
    fun r => [("spirit", r.pt "Spirit" == some (2, 2)), ("counters", r.pt "Tree" == some (4, 4))],
  k "recruit" [{ field := doer "Sergeant" Act.recruit :: wastes 1, library := [bolt] }, {}] [[.use "Sergeant"]]
    fun r => [("soldier", has r .battlefield "Human Soldier")],
  k "empower Jace" [{ field := doer "Student" (Act.empowerJace 2) :: wastes 2 }, {}]
    [[.use "Student", .resolve, .use "Student"]] fun r => [("one Jace with 4", r.counters "Jace" .loyalty == 4)],
  k "assimilate"
    [{ field := doer "Queen" (Act.assimilate T) [tgt .enemy] :: wastes 1 }, { field := [cr "Bear" 1 2 2] }]
    [[.use "Queen", .pick ["Bear"]]] fun r => [("mine", has r .battlefield "Bear" (some 0)), ("size", r.pt "Bear" == some (3, 3)),
      ("Borg", (r.named .battlefield "Bear").all fun o => (r.game.env.chars o).hasSubtype (.creature .borg)
        && (r.game.env.chars o).hasType .artifact)],
  k "blight as a cost"
    [{ field := cr "Hag" 1 2 2 [act [Act.blightCost 1] (.draw .you 1)] :: [cr "Bear" 1 2 2] }, {}]
    [[.use "Hag", .pick ["Bear"]]] fun r => [("shrunk", r.pt "Bear" == some (1, 1)), ("drew", r.handSize 0 == 1)],
  k "forage" [{ field := [cr "Badger" 1 2 2 [act [Act.forage] (grow me 1)]], graveyard := [bolt, bolt, bolt] }, {}]
    [[.use "Badger", .pick ["mode 0"], .pick ["Bolt", "Bolt", "Bolt"]]]
    fun r => [("grew", r.pt "Badger" == some (3, 3)), ("exiled", r.game.exile.length == 3)],
  k "time travel"
    [{ field := doer "Doctor" .timeTravel :: wastes 2, hand := [sorcery "Later" 6 [kw .suspend 5 (g 1), burn 3]] }, {}]
    [[.aside "Later", .use "Doctor", .pick ["Later"], .pick ["remove"]]]
    fun r => [("four left", (r.named .exile "Later").all fun o => (r.game.obj o).counter (.named "time") == 4)],
  k "villainous choice"
    [{ field := doer "Master" (Act.villainousChoice .opponents "lose life" (.loseLife .current 3)
        "discard" (.discard .current 1)) :: wastes 1 }, { hand := [bolt] }]
    [[.use "Master"], [.pick ["discard"]]] fun r => [("discarded", has r .graveyard "Bolt"), ("life", r.life 1 == 20)],
  k "coins and dice" [{ field := doer "Gambler" (.flipCoin (.gainLife .you 1) (.loseLife .you 1) >>
        .rollDie 6 (.gainLife .you .thatMuch)) :: wastes 1 }, {}] [[.use "Gambler"]]
    fun r => [("something", r.life 0 ≥ 20 && r.life 0 ≤ 27)],
  k "a Role replaces the older one"
    [{ field := doer "Witch" (make 1 Token.monster) :: doer "Hag" (make 1 Token.cursed) :: wastes 2 }, {}]
    [[.use "Hag", .pick ["Witch"], .resolve, .use "Witch", .pick ["Witch"]]]
    fun r => [("newest", r.pt "Witch" == some (3, 3)), ("one", r.count .battlefield "Cursed" == 0)],
  k "the game is a draw" [{ field := doer "Angel" .drawGame :: wastes 1 }, {}] [[.use "Angel"]]
    fun r => [("draw", r.game.outcome == some .draw)] ]

def keywordTests : List Test := spellKeywordTests ++ permanentKeywordTests ++ actionTests

end MTG.Test
