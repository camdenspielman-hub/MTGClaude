import MTG.Test.Made

/-!
# Scenarios for larger mechanics that Foundations doesn't use

Split cards, Rooms, merged permanents, dungeons, control of another player, costs for attacking, and
so on, again with made-up cards.
-/

namespace MTG.Test
open MTG.Cards Made

private def half (name : String) (mv : Nat) (as : List Ability) (t : CardType := .instant) : Face :=
  { name, manaCost := some [.generic mv], line := { types := [t] }, abilities := as }
private def split (a b : Face) : Card := { front := a, back := some b, layout := .split }
private def ebbFlow : Card := split
  (half "Ebb" 1 [spell (damageAny 2) [anyTarget]])
  (half "Flow" 2 [kw .fuse, spell (.destroy T) [tgt .creature]])
private def attic : Card :=
  let room (n : String) (mv : Nat) (as : List Ability) : Face :=
    { name := n, manaCost := some [.generic mv], abilities := as
      line := { types := [.enchantment], subtypes := [.enchantment .room] } }
  { front := room "Attic" 1 [.triggered { event := .unlocks false, body := Body.of (.gainLife .you 3) },
      .triggered { event := .fullyUnlocks .you, body := Body.of (.gainLife .you 100) }]
    back := some (room "Cellar" 2 [.triggered { event := .unlocks true, body := Body.of (.draw .you 1) },
      static (.modify (.type .creature &&& .controlledBy .you) [.modPT 1 1])])
    layout := .room }
private def pieces : Card × Card :=
  let top : Card := cr "Upper" 2 2 2 [act (g 1) (.meld .self (field (.named "Lower")))]
  ({ top with
      back := some { name := "Whole", line := { types := [.creature] }, power := some 7, toughness := some 7 }
      layout := .meld },
    cr "Lower" 2 3 3)
private def student : Card :=
  let recite : Face := half "Recite" 1 [burn 2] .sorcery
  let body := cr "Student" 2 2 2 [static (.replacement (.entersDesignated "prepared")), act (g 1) (.designate me "prepared")]
  { front := { body.front with prepare := some recite }, back := some recite, layout := .preparation }

private def dungeonRoom (r : Result) (p : PlayerId) : Option Nat :=
  (r.game.command.find? fun o => (r.game.obj o).owner == p &&
    (r.game.obj o).card.front.line.types.contains .dungeon).map fun o => (r.game.obj o).room

/-- Cards with two halves, and permanents made of several cards. -/
def twoPartTests : List Test := [
  k "a split card has both halves' characteristics except on the stack"
    [{ field := wastes 1
       hand := [ebbFlow] }, {}]
    [[]] fun r => let e := r.game.env; let o := (r.game.player 0).hand.headD 0
      [("mana value", e.manaValue o == 3), ("names", (e.chars o).names == ["Ebb", "Flow"])],
  k "one half of a split card" [{ field := wastes 1, hand := [ebbFlow] }, {}]
    [[.cast "Ebb", .pick ["player 1"]]] fun r => [("hit", r.life 1 == 18)],
  k "fuse" [{ field := wastes 3, hand := [ebbFlow] }, { field := [cr "Bear" 1 2 2] }]
    [[.cast "Ebb" 2, .pick ["player 1"], .pick ["Bear"]]]
    fun r => [("left", r.life 1 == 18), ("right", has r .graveyard "Bear"),
      ("cost", (r.named .battlefield "Forest").any fun o => (r.game.obj o).tapped)],
  k "splice"
    [{ field := wastes 3, hand := [card "Ray" [.generic 1] { types := [.instant], subtypes := [.spell .arcane] }
        [spell (damageAny 2) [anyTarget]],
       instant "Glimpse" 4 [spell (.draw .you 1), kw .splice 0 (g 2) (.subtype (.spell .arcane))]] }, {}]
    [[.cast "Ray", .yes, .pick ["player 1"]]]
    fun r => [("main text", r.life 1 == 18), ("added text", r.handSize 0 == 2), ("still in hand", has r .hand "Glimpse"),
      ("text is gone again", (r.game.player 0).graveyard.all fun o => (r.game.env.chars o).abilities.length == 1)],
  k "a Room enters with the half that was cast unlocked"
    [{ field := cr "Bear" 1 2 2 :: wastes 3, hand := [attic], library := [bolt] }, {}]
    [[.cast "Attic", .resolve, .unlock "Cellar"]]
    fun r => [("left trigger", r.life 0 == 123), ("right trigger", has r .hand "Bolt"), ("static", r.pt "Bear" == some (3, 3))],
  k "a locked half does nothing"
    [{ field := cr "Bear" 1 2 2 :: wastes 3, hand := [attic], library := [bolt] }, {}]
    [[.cast "Cellar" 1, .resolve]]
    fun r => [("no left trigger", r.life 0 == 20), ("right trigger", has r .hand "Bolt"), ("static", r.pt "Bear" == some (3, 3)),
      ("name", has r .battlefield "Cellar"),
      ("mana value", (r.named .battlefield "Cellar").any fun o => r.game.env.manaValue o == 2)],
  k "unlocking costs mana" [{ field := wastes 1, hand := [attic] }, {}]
    [[.cast "Attic", .resolve, .unlock "Cellar"]] fun r => [("locked", r.life 0 == 23), ("name", has r .battlefield "Attic")],
  k "mutate"
    [{ field := cr "Host" 1 2 2 [act (g 1) (.gainLife .you 1)] [.beast] :: wastes 3
       hand := [cr "Horn" 5 6 6 [kw .mutate 0 (g 2), .triggered { event := .mutates .self, body := Body.of (.draw .you 1) }] [.beast]]
       library := [bolt] }, {}]
    [[.cast "Horn" 1, .pick ["Host"], .pick ["on top"], .resolve, .use "Horn"]]
    fun r => [("one permanent", r.count .battlefield "Host" == 0), ("top one's size", r.pt "Horn" == some (6, 6)),
      ("both abilities", r.life 0 == 21 && has r .hand "Bolt")],
  k "the parts of a mutated permanent go to the graveyard together"
    [{ field := cr "Host" 1 2 2 [] [.beast] :: wastes 3, hand := [cr "Horn" 5 6 6 [kw .mutate 0 (g 2)] [.beast], kill] }, {}]
    [[.cast "Horn" 1, .pick ["Host"], .pick ["on the bottom"], .resolve, .cast "Kill", .pick ["Host"]]]
    fun r => [("both", has r .graveyard "Host" && has r .graveyard "Horn"), ("no permanent left", r.count .battlefield "Host" == 0)],
  k "a mutating spell whose target is gone is just a creature"
    [{ field := cr "Host" 1 2 2 [] [.beast] :: wastes 2, hand := [cr "Horn" 5 6 6 [kw .mutate 0 (g 2)] [.beast]] },
     { field := wastes 1, hand := [kill] }]
    [[.cast "Horn" 1, .pick ["Host"]], [.cast "Kill", .pick ["Host"]]]
    fun r => [("entered", r.pt "Horn" == some (6, 6)), ("host died", has r .graveyard "Host")],
  k "mutate needs a target that isn't Human"
    [{ field := cr "Host" 1 2 2 :: wastes 2, hand := [cr "Horn" 5 6 6 [kw .mutate 0 (g 2)] [.beast]] }, {}]
    [[.cast "Horn" 1]] (fun r => [("still in hand", has r .hand "Horn")]) (unfinished := true),
  k "meld"
    [{ field := pieces.1 :: pieces.2 :: wastes 1 }, {}] [[.use "Upper"]]
    fun r => [("one permanent", r.pt "Whole" == some (7, 7)), ("nothing else", r.count .battlefield "Lower" == 0 && r.game.exile.isEmpty)],
  k "a melded permanent comes apart"
    [{ field := pieces.1 :: pieces.2 :: wastes 2, hand := [kill] }, {}] [[.use "Upper", .resolve, .cast "Kill", .pick ["Whole"]]]
    fun r => [("two cards", has r .graveyard "Upper" && has r .graveyard "Lower")],
  k "a prepared creature's spell can be cast once"
    [{ field := wastes 5, hand := [student] }, {}]
    [[.cast "Student", .resolve, .cast "Recite", .resolve, .use "Student", .resolve, .cast "Recite"]]
    fun r => [("twice in all", r.life 1 == 16), ("no copies left", r.game.exile.isEmpty)],
  k "station"
    [{ field := [card "Ship" [.generic 3] { types := [.artifact], subtypes := [.artifact .spacecraft] }
        [kw .station, Ability.stationed 3 [.flying] (some (5, 4))], cr "Pilot" 1 3 3] }, {}]
    [[.use "Ship", .pick ["Pilot"]]]
    fun r => [("creature", r.pt "Ship" == some (5, 4)), ("flies", r.has "Ship" .flying)] ]

/-- Rules about turns, players and combat. -/
def turnTests : List Test := [
  k "soulbond"
    [{ field := cr "Friend" 1 1 1 :: wastes 1
       hand := [cr "Mate" 1 1 1 [kw .soulbond, static (.modify (.self ||| .is .partner) [.modPT 2 2]) (.isA .self .paired)]] }, {}]
    [[.cast "Mate", .pick ["Friend"]]]
    fun r => [("both grow", r.pt "Mate" == some (3, 3) && r.pt "Friend" == some (3, 3))],
  k "soulbond ends when one leaves"
    [{ field := cr "Friend" 1 1 1 :: wastes 2
       hand := [kill, cr "Mate" 1 1 1 [kw .soulbond, static (.modify (.self ||| .is .partner) [.modPT 2 2]) (.isA .self .paired)]] }, {}]
    [[.cast "Mate", .pick ["Friend"], .resolve, .cast "Kill", .pick ["Friend"]]]
    fun r => [("alone", r.pt "Mate" == some (1, 1))],
  k "soulbond when the other creature enters"
    [{ field := cr "Mate" 1 1 1 [kw .soulbond, static (.modify (.self ||| .is .partner) [.modPT 2 2]) (.isA .self .paired)] :: wastes 1
       hand := [cr "Friend" 1 1 1] }, {}]
    [[.cast "Friend", .yes]]
    fun r => [("both grow", r.pt "Mate" == some (3, 3) && r.pt "Friend" == some (3, 3))],
  k "venture into the dungeon"
    [{ field := doer "Delver" (.venture none) :: wastes 4 }, {}]
    [[.use "Delver", .pick ["Lost Mine of Phandelver"], .resolve, .use "Delver", .pick ["Goblin Lair"], .resolve,
      .use "Delver", .pick ["Dark Pool"], .resolve]]
    fun r => [("goblin", has r .battlefield "Goblin"), ("dark pool", r.life 1 == 19), ("room", dungeonRoom r 0 == some 4)],
  k "completing a dungeon"
    [{ field := doer "Delver" (.venture none) :: wastes 4, library := [forest, bolt] }, {}]
    [[.use "Delver", .pick ["Lost Mine of Phandelver"], .resolve, .use "Delver", .pick ["Mine Tunnels"], .resolve,
      .use "Delver", .pick ["Dark Pool"], .resolve, .use "Delver"]]
    fun r => [("left the game", dungeonRoom r 0 == none), ("drew", r.handSize 0 == 1),
      ("completed", (r.game.player 0).designations.contains "completed a dungeon")],
  k "the initiative"
    [{ field := doer "Leader" (.takeInitiative .you) :: wastes 1, library := [forest] }, {}]
    [[.use "Leader", .pick ["Forest"], .wait .upkeep true, .pick ["Lost Well"], .resolve]]
    fun r => [("found a land", has r .hand "Forest"), ("moved on", dungeonRoom r 0 == some 2)],
  k "combat damage takes the initiative"
    [{ field := [cr "Bear" 1 2 2] }, { field := doer "Leader" (.takeInitiative .you) :: wastes 1, library := [forest] }]
    [[.wait .endStep true, .wait .main1 true, .attack ["Bear"], .wait .endCombat], [.wait .main1 true, .use "Leader"]]
    fun r => [("moved", (r.game.player 0).designations.contains "initiative" &&
      !(r.game.player 1).designations.contains "initiative"), ("ventured", dungeonRoom r 0 == some 0)],
  k "controlling another player"
    [{ field := doer "Puppeteer" (.controlNextTurn .opponents) :: wastes 1 }, { field := wastes 1, hand := [bolt] }]
    [[.use "Puppeteer", .wait .main1 true, .cast "Bolt", .pick ["player 1"], .resolve]]
    fun r => [("own turn", r.game.active == 1), ("own spell", r.life 1 == 17), ("own mana", r.tapped "Forest")],
  k "control ends with the turn"
    [{ field := doer "Puppeteer" (.controlNextTurn .opponents) :: wastes 1 }, { field := wastes 1, hand := [bolt] }]
    [[.use "Puppeteer"], [.wait .upkeep, .cast "Bolt", .pick ["player 0"]]]
    fun r => [("after the controlled turn", r.game.turn == 7), ("cast by its owner", r.life 0 == 17)],
  k "a cost to attack"
    [{ field := cr "A" 1 2 2 :: cr "B" 1 2 2 :: wastes 2 },
     { field := [card "Toll" [.generic 3] { types := [.enchantment] } [static (.attackCost (.type .creature) true (g 2))]] }]
    [[.attack ["A"], .wait .endCombat]] fun r => [("paid", r.life 1 == 18 && (r.named .battlefield "Forest").any fun o => (r.game.obj o).tapped)],
  k "a cost to attack that can't be paid"
    [{ field := cr "A" 1 2 2 :: cr "B" 1 2 2 :: wastes 2 },
     { field := [card "Toll" [.generic 3] { types := [.enchantment] } [static (.attackCost (.type .creature) true (g 2))]] }]
    [[.attack ["A", "B"], .wait .endCombat]]
    fun r => [("nobody attacks", r.life 1 == 20), ("untapped", !r.tapped "A" && !r.tapped "Forest")],
  k "nobody has to pay to attack"
    [{ field := cr "A" 1 2 2 [static (.modifySelf [.quality .mustAttack])] :: wastes 2 },
     { field := [card "Toll" [.generic 3] { types := [.enchantment] } [static (.attackCost (.type .creature) true (g 2))]] }]
    [[.wait .endCombat]] fun r => [("stays home", r.life 1 == 20)],
  k "a cost to block"
    [{ field := [cr "A" 1 2 2, card "Whip" [.generic 3] { types := [.enchantment] } [static (.blockCost (.type .creature) (g 1))]] },
     { field := cr "Wall" 1 0 4 :: wastes 1 }]
    [[.attack ["A"], .wait .endCombat], [.block [("Wall", "A")]]]
    fun r => [("blocked", r.life 1 == 20), ("paid", r.tapped "Forest")],
  k "an additional trigger"
    [{ field := card "Echo" [.generic 3] { types := [.artifact] } [static (.extraTrigger (some (.enters (.type .creature))) .any)] :: wastes 1
       hand := [cr "Sage" 1 1 1 [etb (.gainLife .you 2)]] }, {}]
    [[.cast "Sage"]] fun r => [("twice", r.life 0 == 24)],
  k "two effects make it trigger three times"
    [{ field := card "Echo" [.generic 3] { types := [.artifact] } [static (.extraTrigger (some (.enters (.type .creature))) .any)] ::
        card "Echo" [.generic 3] { types := [.artifact] } [static (.extraTrigger (some (.enters (.type .creature))) .any)] :: wastes 1
       hand := [cr "Sage" 1 1 1 [etb (.gainLife .you 2)]] }, {}]
    [[.cast "Sage"]] fun r => [("three times", r.life 0 == 26)],
  k "skipping the next draw step"
    [{ field := doer "Hermit" (.skipNext .you .draw) :: wastes 1 }, {}] [[.use "Hermit", .wait .main1 true, .wait .main1 true, .pick []]]
    (fun r => [("no card", r.game.turn == 8 && r.handSize 0 == 0)]) (unfinished := true),
  k "skipping a combat phase"
    [{ field := cr "A" 1 2 2 :: doer "Monk" (.skipNext .you .beginCombat) :: wastes 1 }, {}]
    [[.use "Monk", .attack ["A"]]] (fun r => [("attacked only two turns later", r.game.turn == 7)]),
  k "skipping a turn"
    [{ field := doer "Hermit" (.skipTurn .opponents) :: wastes 1 }, {}] [[.use "Hermit", .wait .upkeep true, .wait .upkeep]]
    fun r => [("mine again", r.game.turn == 6 && r.game.active == 0)],
  k "damage that can't be prevented"
    [{ field := card "Sun" [.generic 3] { types := [.artifact] } [static (.cantPrevent .any)] :: wastes 1, hand := [bolt] },
     { field := [cr "Knight" 1 2 2 [.keyword { kind := .protection, quality := .any }]] }]
    [[.cast "Bolt", .pick ["player 1"]]] fun r => [("hit", r.life 1 == 17)],
  k "exchanging control"
    [{ field := doer "Trader" (.exchangeControl .self (.target 0)) [tgt (.type .creature)] :: wastes 1 }, { field := [cr "Bear" 1 2 2] }]
    [[.use "Trader", .pick ["Bear"]]]
    fun r => [("swapped", has r .battlefield "Bear" (some 0) && has r .battlefield "Trader" (some 1))],
  k "exchanging life totals"
    [{ field := doer "Healer" (.exchangeLife .opponents) :: wastes 1, life := 3 }, { life := 25 }]
    [[.use "Healer"]] fun r => [("swapped", r.life 0 == 25 && r.life 1 == 3)],
  k "ending the combat phase"
    [{ field := cr "A" 1 2 2 :: doer "Envoy" .endCombat :: wastes 1 }, {}]
    [[.attack ["A"], .wait .declareAttackers, .use "Envoy"]]
    fun r => [("no damage", r.life 1 == 20), ("second main phase", r.game.step == .main2)],
  k "assist"
    [{ field := wastes 1, hand := [sorcery "Big" 4 [kw .assist, burn 2]] }, { field := wastes 3 }]
    [[.cast "Big", .pick ["player 1"]], [.num 3]]
    fun r => [("cast", r.life 1 == 18), ("all paid", (r.named .battlefield "Forest").any fun o => (r.game.obj o).tapped)],
  k "a legendary sorcery needs a legendary creature"
    [{ field := wastes 1, hand := [card "Edict" [.generic 1] { supertypes := [.legendary], types := [.sorcery] } [burn 3]] }, {}]
    [[.cast "Edict"]] (fun r => [("not cast", r.life 1 == 20)]) (unfinished := true),
  k "committing a crime"
    [{ field := cr "Thief" 1 1 1 [.triggered { event := .commitsCrime .you, body := Body.of (.gainLife .you 1) }] :: wastes 2
       hand := [bolt, kill] }, { field := [cr "Bear" 1 2 2] }]
    [[.cast "Bolt", .pick ["player 1"], .resolve, .cast "Kill", .pick ["Thief"]]] fun r => [("once", r.life 0 == 21)],
  k "expend"
    [{ field := cr "Raccoon" 1 1 1 [.triggered { event := .expends .you 4, body := Body.of (.gainLife .you 1) }] :: wastes 6
       hand := [sorcery "A" 3 [burn 1], sorcery "B" 2 [burn 1], sorcery "C" 1 [burn 1]] }, {}]
    [[.cast "A", .resolve, .cast "B", .resolve, .cast "C"]] fun r => [("only when passing four", r.life 0 == 21)],
  k "behold"
    [{ field := wastes 1, hand := [card "Roar" [.generic 1] { types := [.sorcery] }
        [staticIn [.stack] (.additionalCost [.behold (.subtype (.creature .dragon))]), burn 2], cr "Wyrm" 6 6 6 [] [.dragon]] }, {}]
    [[.cast "Roar", .pick ["Wyrm"]]] fun r => [("cast", r.life 1 == 18), ("kept", has r .hand "Wyrm")],
  k "what's attached phases out and in along with its host"
    [{ field := [cr "Phantom" 1 2 2 [kw .phasing], cane], hand := [] }, {}]
    [[.use "Cane", .pick ["Phantom"], .wait .endStep true, .wait .main1 true]]
    fun r => [("both gone", r.game.turn == 7 && !has r .battlefield "Phantom" && !has r .battlefield "Cane")],
  k "and they come back attached"
    [{ field := [cr "Phantom" 1 2 2 [kw .phasing], cane], hand := [] }, {}]
    [[.use "Cane", .pick ["Phantom"], .wait .endStep true, .wait .main1 true, .wait .endStep true, .wait .main1 true]]
    fun r => [("both back", r.game.turn == 9 && r.pt "Phantom" == some (3, 3))],
  k "a flip card"
    [{ field := monk :: wastes 1 }, {}] [[.use "Monk"]]
    fun r => [("flipped", r.pt "Sage" == some (4, 4)), ("same cost", (r.named .battlefield "Sage").any fun o =>
      let c := r.game.env.chars o; r.game.env.manaValue o == 1 && c.isLegendary)],
  k "a copy of a flipped permanent isn't flipped"
    [{ field := monk :: doer "Mirror" (.copyToken .you 1 (.target 0) [] false false) [tgt (.type .creature)] :: wastes 2 }, {}]
    [[.use "Monk", .resolve, .use "Mirror", .pick ["Sage"]]]
    fun r => [("the top half", r.count .battlefield "Monk" == 1 && r.count .battlefield "Sage" == 1)],
  -- the abilities that would define what the copy gets its own values for aren't copied (707.9d)
  k "a copy with its own power, toughness and creature types"
    [{ field := [cr "Shifter" 1 2 2 [kw .changeling, .static (.defines [.setPT (some 5) (some 5)]) .always everywhere, kw .devoid],
                 doer "Mirror" (.copyToken .you 1 (.target 0) [.setPT (some 1) (some 1), .setSubtypes [.creature .bird]] false false)
                   [tgt (.type .creature)]] ++ wastes 1 }, {}]
    [[.use "Mirror", .pick ["Shifter"]]]
    fun r => [("the original", r.pt "Shifter" == some (5, 5)),
              ("the copy", (r.named .battlefield "Shifter").any fun o => let c := r.game.env.chars o
                c.power == some 1 && c.toughness == some 1 && c.subtypes == [.creature .bird] && !c.hasSubtype (.creature .elf)
                  && c.abilities.length == 1)],
  k "a flip card is only its top half elsewhere"
    [{ field := monk :: wastes 2, hand := [bounce] }, {}] [[.use "Monk", .resolve, .cast "Bounce", .pick ["Sage"]]]
    fun r => [("in hand", has r .hand "Monk")],
  k "a defeated Siege is cast transformed"
    [{ field := wastes 2, hand := [siege, bolt] }, {}]
    [[.cast "Invasion", .resolve, .cast "Bolt", .pick ["Invasion"], .pick ["Invasion"]]]
    fun r => [("back face", r.pt "Titan" == some (6, 6)), ("free", has r .battlefield "Titan" (some 0))],
  k "a Siege can be attacked by its controller, but not by its protector"
    [{ field := cr "A" 1 3 3 :: wastes 1, hand := [siege] }, { field := [cr "B" 1 3 3] }]
    [[.cast "Invasion"]] fun r =>
      let can (p : PlayerId) := (r.game.env.defenders p).any fun | .object _ => true | _ => false
      [("controller", can 0), ("protector", !can 1)],
  k "an ability transforms its permanent only once"
    [{ field := { front := half "Wolf" 1 [act [] (.transform me)] .creature |> body 1
                  back := some (half "Beast" 0 [act [] (.transform me)] .creature |> body 5), layout := .transforming } :: [] }, {}]
    [[.use "Wolf", .use "Wolf", .resolve, .resolve]] fun r => [("still transformed", r.pt "Beast" == some (5, 5))],
  k "a triggered mana ability"
    [{ field := card "Flare" [.generic 3] { types := [.enchantment] }
        [.triggered { event := .tapsForMana .you (.type .land), body := Body.of (.addMana (.exactly [.color .green])) }] ::
        wastes 1, hand := [sorcery "Big" 2 [burn 2]] }, {}]
    [[.cast "Big"]] fun r => [("two mana from one land", r.life 1 == 18)],
  k "the mana value of a melded permanent" [{ field := pieces.1 :: pieces.2 :: wastes 1 }, {}] [[.use "Upper"]]
    fun r => [("sum", (r.named .battlefield "Whole").any fun o => r.game.env.manaValue o == 4)],
  k "nothing starts attacking outside combat"
    [{ field := wastes 1, hand := [sorcery "Rush" 1 [spell (.create .you 1 raider false true)]] }, {}]
    [[.cast "Rush"]] fun r => [("not attacking", r.count .battlefield "Raider" == 1 && r.game.combat.attackers.isEmpty)] ]
where
  cane : Card := card "Cane" [.generic 1] { types := [.artifact], subtypes := [.artifact .equipment] }
    [kw .equip, attachedGets 1 1]
  raider : Face := { name := "Raider", line := { types := [.creature] }, power := some 1, toughness := some 1 }
  monk : Card := { cr "Monk" 1 1 1 [act (g 1) (.flip me)] with
    back := some { name := "Sage", line := { supertypes := [.legendary], types := [.creature] }
                   power := some 4, toughness := some 4 }
    layout := .flip }
  body (n : Int) (f : Face) : Face := { f with power := some n, toughness := some n }
  siege : Card := {
    front := { name := "Invasion", manaCost := some [.generic 1], defense := some 3
               line := { types := [.battle], subtypes := [.battle .siege] } }
    back := some (body 6 (half "Titan" 0 [] .creature)), layout := .transforming }
  bounce : Card := instant "Bounce" 1 [spell (.toHand T) [tgt .permanentCard]]

/-- Exile the top card of your library.  You may play it this turn. -/
private def seer (as : List Cost := g 1) : Card :=
  cr "Seer" 1 1 1 [act as (.exileTop .you 1 >> .mayPlay (.ref .it) playIt .endOfTurn)]
private def dayNight : Card := {
  front := half "Day" 1 [burn 1] .sorcery
  back := some { name := "Night", line := { types := [.land] }, abilities := [tapFor [.colorless]] }
  layout := .modalDoubleFaced }
private def quester (mv := 2) : Card := { cr "Quester" mv 2 2 with
  back := some (half "Quest" 1 [burn 2] .sorcery), layout := .adventure }

/-- 118.9, 601.3e, 709.3, 712.8b: cards cast from unusual places keep their own unusual costs and faces. -/
def waysTests : List Test :=
  let cascader := sorcery "Cascader" 3 [kw .cascade]
  let evoker := cr "Mull" 5 4 4 [kw .evoke 0 (g 1), etb (.gainLife .you 2)]
  let warper := cr "Warper" 5 4 4 [kw .warp 0 (g 1)]
  let freely := card "Freely" [.generic 9] { types := [.enchantment] }
    [static (.permission { filter := .owned, cost := .free })]
  let ambusher := cr "Ambusher" 4 2 2
    [staticIn [.hand] (.permission { additional := g 1, asFlash := true })]
  [
  k "evoke from exile" [{ field := seer :: wastes 2, library := [evoker] }, {}]
    [[.use "Seer", .resolve, .cast "Mull" 1]] fun r => [("gained", r.life 0 == 22), ("sacrificed", has r .graveyard "Mull")],
  k "warp only from hand" [{ field := seer :: wastes 2, library := [warper] }, {}]
    [[.use "Seer", .resolve, .cast "Warper" 1]] (fun r => [("still in exile", !has r .battlefield "Warper")]) (unfinished := true),
  k "a free spell with an extra cost to cast it as an instant"
    [{ hand := [bolt "Later"] }, { field := freely :: wastes 1, hand := [ambusher] }]
    [[], [.wait .upkeep, .cast "Ambusher" 3]] fun r => [("cast on the other player's turn", has r .battlefield "Ambusher" && r.game.turn == 6)],
  k "the back of a modal double-faced card from exile" [{ field := seer :: wastes 1, library := [dayNight] }, {}]
    [[.use "Seer", .resolve, .play "Day"]] fun r => [("land", has r .battlefield "Night")],
  k "an adventure from exile, then the creature" [{ field := seer :: wastes 4, library := [quester] }, {}]
    [[.use "Seer", .resolve, .cast "Quester" 1, .resolve, .cast "Quester"]]
    fun r => [("adventure", r.life 1 == 18), ("creature", has r .battlefield "Quester")],
  k "no second adventure" [{ field := wastes 4, hand := [quester] }, {}] [[.cast "Quester" 1]]
    fun r => [("adventure", r.life 1 == 18),
      ("only the creature", (r.named .exile "Quester").any fun o => (r.game.env.permissions 0 o).length == 1)],
  k "cascade into an adventure" [{ field := wastes 3, hand := [cascader], library := [quester] }, {}]
    [[.cast "Cascader", .yes, .pick ["Quest"]]] fun r => [("adventure", r.life 1 == 18), ("then in exile", has r .exile "Quester")] ]

def mechanicTests : List Test := twoPartTests ++ turnTests ++ waysTests

end MTG.Test
