import MTG.Test.Made

/-!
# Unusual choices, and actions of an unusual kind

Choices that somebody else makes, modes with pawprints, changed targets, special actions, cards that are
face down in exile, exchanges, searches, and cards from outside the game.
-/

namespace MTG.Test
open MTG MTG.Cards MTG.Test.Made
open Filter

private def ench (name : String) (as : List Ability) : Card :=
  card name [.generic 1] { types := [.enchantment] } as
private def gain (n : Amount := 1) : Effect := .gainLife .you n
private def stage (name : String) (sides : List Side) (adjust : Game → Game) (script : List (List Say))
    (checks : Result → List (String × Bool)) (unfinished := false) : Test :=
  { name, start := fun _ => adjust (position sides), script, checks, unfinished }
private def outside (p : PlayerId) (cs : List Card) (g : Game) : Game := cs.foldl (·.addOutside p ·) g

private def chosenByOthers : List Test :=
  let evil (ms : List Mode) : Card := sorcery "Offer" 1 [.spell { modes := ms, modal := true, chooser := some .opponents }]
  let two : List Mode := [mode (gain 1), mode (gain 5)]
  let theirs : Card := sorcery "Duel" 1 [spell (.destroy T >> .tap T2) [{ tgt mine with chooser := some .opponents }, tgt enemy]]
  let seasons : List Mode := [{ effect := gain 1, pawprints := 1 }, { effect := gain 10, pawprints := 2 }, { effect := gain 100, pawprints := 3 }]
  let paws (again : Bool) : Card := sorcery "Season" 1 [.spell { modes := seasons, modal := true, mayRepeat := again, pawprints := some 5 }]
  [ k "an opponent chooses the mode" [{ field := wastes 1, hand := [evil two] }, {}] [[.cast "Offer"], [.pick ["mode 1"]]] fun r => [("the second", r.life 0 == 25)],
    k "you choose which opponent chooses" [{ field := wastes 1, hand := [evil two] }, {}, {}] [[.cast "Offer", .pick ["player 2"]], [], [.pick ["mode 1"]]]
      fun r => [("player 2 chose", r.life 0 == 25)],
    k "an opponent chooses one of the targets" [{ field := [bear "A", bear "B"] ++ wastes 1, hand := [theirs] }, { field := [bear "C", bear "D"] }]
      [[.cast "Duel", .pick ["D"]], [.pick ["B"]]] fun r => [("B is gone", r.count .battlefield "B" == 0 && r.count .battlefield "A" == 1), ("D is tapped", r.tapped "D" && !r.tapped "C")],
    k "an opponent chooses a target of an ability" [{ field := [bear "A", bear "B", ench "Altar" [act [] (.destroy T) [{ tgt mine with chooser := some .opponents }]]] }, {}]
      [[.use "Altar"], [.pick ["B"]]] fun r => [("B is gone", r.count .battlefield "B" == 0)],
    k "pawprints" [{ field := wastes 1, hand := [paws false] }, {}] [[.cast "Season", .pick ["mode 1"], .pick ["mode 2"]]] fun r => [("two and three", r.life 0 == 130)],
    k "at most five pawprints" [{ field := wastes 1, hand := [paws false] }, {}] [[.cast "Season", .pick ["mode 2"], .pick ["mode 0", "mode 2"]]] fun r => [("three and one", r.life 0 == 121)],
    k "pawprints, the same mode more than once" [{ field := wastes 1, hand := [paws true] }, {}]
      [[.cast "Season", .pick ["mode 1"], .pick ["mode 1"], .pick ["mode 0"]]] fun r => [("2 + 2 + 1", r.life 0 == 41)] ]

private def retargeting : List Test :=
  let two : Card := instant "Twin" 1 [spell (damageTo T 2 >> damageTo T2 2) [tgt .creature, tgt .creature]]
  let veer (how : TargetChange) (f : Filter := .any) : Card := instant "Veer" 1 [spell (.changeTarget (.target 0) how) [tgtSpell f]]
  let field := [bear "A", bear "B", bear "C", bear "D"]
  let zada : Card := cr "Zada" 1 3 3 [whenever (.casts .you (.targetingOnly .self)) (.copyForEach .event (some (mine &&& other)) none)]
  let grow' : Card := instant "Grow" 1 [spell (pump T 1 1) [tgt mine]]
  [ k "change any targets" [{ field := field ++ wastes 2, hand := [two, veer .any] }, {}]
      [[.cast "Twin", .pick ["A"], .pick ["B"], .cast "Veer", .pick ["A"], .pick ["C"]]] fun r => [("A and C", r.count .graveyard "A" == 1 && r.count .graveyard "C" == 1)],
    k "change all targets" [{ field := field ++ wastes 2, hand := [two, veer .all] }, {}]
      [[.cast "Twin", .pick ["A"], .pick ["B"], .cast "Veer", .pick ["C"], .pick ["D"]]] fun r => [("C and D", r.count .graveyard "C" == 1 && r.count .graveyard "D" == 1)],
    k "change all targets, but one can't be changed" [{ field := [bear "A"] ++ wastes 2, hand := [bolt, instant "Both" 1 [spell (damageTo T 2 >> damageAny 3 1) [tgt .creature, tgtPlayer]], veer .all] }, {}]
      [[.cast "Both", .pick ["A"], .pick ["player 1"], .cast "Veer"]] fun r => [("nothing changed", r.life 1 == 17 && r.count .graveyard "A" == 1)],
    k "change one target" [{ field := field ++ wastes 2, hand := [two, veer .one] }, {}]
      [[.cast "Twin", .pick ["A"], .pick ["B"], .cast "Veer", .pick ["C"]]] fun r => [("only the first", r.count .graveyard "C" == 1 && r.count .graveyard "B" == 1)],
    k "a spell that targets only one thing" [{ field := field ++ wastes 2, hand := [two, veer .all (.targetingOnly .creature)] }, {}]
      [[.cast "Twin", .pick ["A"], .pick ["A"], .cast "Veer", .pick ["B"], .pick ["B"]]] fun r => [("it could be changed", r.count .graveyard "B" == 1 && r.count .graveyard "A" == 0)],
    k "a spell that targets two things" [{ field := field ++ wastes 2, hand := [two, veer .all (.targetingOnly .creature)] }, {}]
      [[.cast "Twin", .pick ["A"], .pick ["B"], .cast "Veer"]] (unfinished := true) fun r => [("no target for Veer", r.count .hand "Veer" == 1 || r.game.turn > 5)],
    k "a copy for each other creature it could target" [{ field := [zada, bear, bear "Cub"] ++ wastes 1, hand := [grow'] }, { field := [bear "Foe"] }]
      [[.cast "Grow", .pick ["Zada"]]] fun r => [("each grew", r.pt "Zada" == some (4, 4) && r.pt "Bear" == some (3, 3) && r.pt "Cub" == some (3, 3) && r.pt "Foe" == some (2, 2))],
    k "a copy with a stated target" [{ field := [ench "Mirror" [whenever (.casts .you (.targeting .creature)) (.copyTargeting .event (.target 0)) [tgt mine]], bear, bear "Cub"] ++ wastes 1, hand := [grow'] }, {}]
      [[.cast "Grow", .pick ["Bear"], .pick ["Cub"]]] fun r => [("both grew", r.pt "Bear" == some (3, 3) && r.pt "Cub" == some (3, 3))],
    k "a copy that couldn't have that target" [{ field := [ench "Mirror" [whenever (.casts .you (.targeting .creature)) (.copyTargeting .event (.target 0)) [tgt .creature]], bear] ++ wastes 1, hand := [grow'] }, { field := [bear "Foe"] }]
      [[.cast "Grow", .pick ["Bear"], .pick ["Foe"]]] fun r => [("no copy", r.pt "Bear" == some (3, 3) && r.pt "Foe" == some (2, 2))] ]

private def flashes : List Test :=
  let quick : Card := sorcery "Rush" 1 [.static (.permission { asFlash := true, additional := g 2, tag := "in a hurry" }) .always [.hand], spell (gain 5)]
  let friend : Card := cr "Friend" 1 2 2 [.static (.modifySelf [.has .flash]) (youControl (.named "Bear")) [.hand]]
  [ k "flash for an additional cost" [{ field := wastes 3, hand := [quick] }, {}] [[.wait .beginCombat, .cast "Rush" 1, .wait .main2]]
      fun r => [("cast in combat", r.life 0 == 25 && r.game.turn == 5)],
    k "… which can't be paid" [{ field := wastes 2, hand := [quick] }, {}] [[.wait .beginCombat, .cast "Rush" 1]] fun r => [("not cast", r.life 0 == 20)],
    k "flash on a condition" [{ field := bear :: wastes 1, hand := [friend] }, {}] [[.wait .beginCombat, .cast "Friend", .wait .main2]]
      fun r => [("cast in combat", r.count .battlefield "Friend" == 1 && r.game.turn == 5)],
    k "flash on a condition that isn't met" [{ field := wastes 1, hand := [friend] }, {}] [[.wait .beginCombat, .cast "Friend", .resolve, .wait .beginCombat]] fun r => [("not in combat", r.game.turn > 5)] ]

private def specialActions : List Test :=
  let curse : Card := instant "Curse" 1 [spell (.stoppable .each (g 2) (.modify T [.modPT (-1) (-1)] .forever)) [tgt .creature]]
  let later : Card := instant "Later" 1 [spell (.stoppable .each (g 2) (.delayed (.begins .endStep .each) (Body.of (gain 5))))]
  let arbiter : Card := cr "Arbiter" 1 2 2 [static (.ignorable (g 2) .each (.cantCast .any))]
  let vulture : Card := cr "Vulture" 9 3 2 [static .discardAnyTime]
  let morph : Card := cr "Shifter" 1 1 1 [kw .morph 0 [.mana [.x]], whenever (.turnedFaceUp .self) (gain .x)]
  let wizard : Card := cr "Copycat" 1 1 1 [whenever (.casts .you .spell) (gain (.xOf .event))]
  [ k "paying to end an effect" [{ field := bear :: wastes 1, hand := [curse] }, { field := wastes 2 }]
      [[.cast "Curse", .pick ["Bear"]], [.resolve, .special "stop Curse"]] fun r => [("back to normal", r.pt "Bear" == some (2, 2))],
    k "paying to stop a delayed trigger" [{ field := wastes 3, hand := [later] }, {}]
      [[.cast "Later", .resolve, .special "stop Later", .wait .upkeep]] fun r => [("nothing happened", r.life 0 == 20)],
    k "an effect that nobody ends" [{ field := wastes 3, hand := [later] }, {}] [[.cast "Later", .wait .upkeep]] fun r => [("it happened", r.life 0 == 25)],
    k "ignoring an effect for a turn" [{ field := wastes 3, hand := [sorcery "Hope" 1 [spell (gain 5)]] }, { field := [arbiter] }]
      [[.special "ignore Arbiter", .cast "Hope"]] fun r => [("cast", r.life 0 == 25)],
    k "not ignoring it" [{ field := wastes 3, hand := [sorcery "Hope" 1 [spell (gain 5)]] }, { field := [arbiter] }] [[.cast "Hope"]] (unfinished := true) fun r => [("not cast", r.life 0 == 20)],
    k "discarding a card at any time" [{ hand := [vulture], field := [ench "Wake" [whenever (.discards .you .any) (gain 1)]] }, {}]
      [[.special "throw away Vulture"]] fun r => [("discarded", r.count .graveyard "Vulture" == 1 && r.life 0 == 21)],
    k "X in a morph cost" [{ field := wastes 7, hand := [morph] }, {}] [[.cast "Shifter" 1, .resolve, .faceUp "Shifter", .num 4]] fun r => [("X is 4", r.life 0 == 24)],
    k "X of another object" [{ field := wizard :: wastes 4, hand := [card "Blaze" [.x, .generic 1] { types := [.sorcery] } [spell (damageEach .opponents .x)]] }, {}]
      [[.cast "Blaze", .num 3]] fun r => [("both use 3", r.life 0 == 23 && r.life 1 == 17)] ]

private def faceDownExile : List Test :=
  let vault (who : Option Who) (f : Filter := .exiledWith .self) : Card := ench "Vault" [etb (.exileFaceDown (.top .you 1) who),
    static (.permission { zone := .exile, filter := f, lands := true })]
  let library := [sorcery "Secret" 1 [spell (gain 5)]]
  -- drawing a card is part of paying mana
  let lens : Card := ench "Lens" [whenever (.tapsForMana .you .land) (.addMana (.exactly [.colorless]) >> .draw .you 1)]
  [ k "playing a card that's face down in exile" [{ field := wastes 2, hand := [vault (some .you)], library }, {}]
      [[.cast "Vault", .resolve, .cast "Secret"]] fun r => [("cast", r.life 0 == 25)],
    k "a face-down card you can't look at" [{ field := wastes 2, hand := [vault none], library }, {}]
      [[.cast "Vault", .resolve, .cast "Secret"]] (unfinished := true) fun r => [("not cast", r.life 0 == 20)],
    k "a face-down card with the wrong quality" [{ field := wastes 2, hand := [vault (some .you) (.exiledWith .self &&& .creature)], library }, {}]
      [[.cast "Vault", .resolve, .cast "Secret"]] (unfinished := true) fun r => [("not cast", r.life 0 == 20)],
    k "a face-down card has no characteristics" [{ field := wastes 3, hand := [vault none, sorcery "Count" 1 [spell (gain (.count (.all .exile .sorcery)) >> gain (.mul 10 (.count (.all .exile .any))))]], library }, {}]
      [[.cast "Vault", .resolve, .cast "Count"]] fun r => [("one card, not a sorcery", r.life 0 == 30)],
    k "a card drawn while casting a spell" [{ field := lens :: wastes 1, hand := [sorcery "Burial" 1 [static (.additionalCost [.discard 1 .creature]), spell (gain 5)]], library := [bear "Cub"] }, {}]
      [[.cast "Burial"]] fun r => [("the drawn Cub couldn't pay", r.life 0 == 20 && r.game.turn == 5)],
    k "… unlike a card that was already there" [{ field := lens :: wastes 1, hand := [bear, sorcery "Burial" 1 [static (.additionalCost [.discard 1 .creature]), spell (gain 5)]], library := [bear "Cub"] }, {}]
      [[.cast "Burial"]] fun r => [("Bear paid, and Cub was drawn", r.life 0 == 25 && r.count .hand "Cub" == 1)],
    k "that card can be used afterward" [{ field := lens :: wastes 2, hand := [sorcery "Hope" 1 [spell (gain 5)]], library := [cr "Cub" 1 2 2] }, {}]
      [[.cast "Hope", .resolve, .cast "Cub"]] fun r => [("both cast", r.life 0 == 25 && r.count .battlefield "Cub" == 1)] ]

private def moving : List Test :=
  let role : Face := { name := "Role", line := { types := [.enchantment], subtypes := [.enchantment .aura] }, abilities := [.enchant enemy, attachedGets 1 1] }
  let rags : Card := { front := { name := "Rags", manaCost := some [.generic 1], line := { types := [.enchantment], subtypes := [.enchantment .aura] }, abilities := [.enchant mine, attachedGets 1 1] } }
  let vanish : Card := ench "Oubliette" [etb (.phaseOutUntilLeaves T) [tgt .creature]]
  [ k "an Aura returns attached to something" [{ field := bear :: wastes 1, graveyard := [rags], hand := [sorcery "Mend" 1 [spell (.putOnto T { attachedTo := some (.target 1) }) [tgtIn .graveyard .enchantment, tgt .creature]]] }, { field := [bear "Foe"] }]
      [[.cast "Mend", .pick ["Rags"], .pick ["Bear"]]] fun r => [("attached", r.pt "Bear" == some (3, 3))],
    k "an Aura that can't be attached there stays" [{ field := bear :: wastes 1, graveyard := [rags], hand := [sorcery "Mend" 1 [spell (.putOnto T { attachedTo := some (.target 1) }) [tgtIn .graveyard .enchantment, tgt .creature]]] }, { field := [bear "Foe"] }]
      [[.cast "Mend", .pick ["Rags"], .pick ["Foe"]]] fun r => [("still in the graveyard", r.count .graveyard "Rags" == 1)],
    k "an Aura token that can't be attached isn't created" [{ field := bear :: wastes 1, hand := [sorcery "Cast" 1 [spell (.createAttached .you role (.target 0)) [tgt .creature]]] }, {}]
      [[.cast "Cast", .pick ["Bear"]]] fun r => [("no token", r.count .battlefield "Role" == 0 && r.pt "Bear" == some (2, 2))],
    k "an Aura token attached to a creature" [{ field := bear :: wastes 1, hand := [sorcery "Cast" 1 [spell (.createAttached .you role (.target 0)) [tgt .creature]]] }, { field := [bear "Foe"] }]
      [[.cast "Cast", .pick ["Foe"]]] fun r => [("attached", r.pt "Foe" == some (3, 3))],
    k "phased out until something leaves" [{ field := wastes 1, hand := [vanish] }, { field := [bear] }]
      [[.cast "Oubliette", .pick ["Bear"], .wait .upkeep, .wait .main1], [.wait .main1, .wait .main2]] fun r => [("still phased out", r.count .battlefield "Bear" == 0)],
    k "it leaves" [{ field := wastes 2, hand := [vanish, instant "Smash" 1 [spell (.destroy T) [tgt .enchantment]]] }, { field := [bear] }]
      [[.cast "Oubliette", .pick ["Bear"], .resolve, .cast "Smash", .pick ["Oubliette"]]] fun r => [("back", r.count .battlefield "Bear" == 1)],
    k "it left before the ability resolved" [{ field := wastes 2, hand := [vanish, instant "Smash" 1 [spell (.destroy T) [tgt .enchantment]]] }, { field := [bear] }]
      [[.cast "Oubliette", .wait .main1, .pick ["Bear"], .cast "Smash", .pick ["Oubliette"]]] fun r => [("never phased out", r.count .battlefield "Bear" == 1)],
    k "everything phases in" [{ field := wastes 2, hand := [vanish, sorcery "Tide" 1 [spell (.phaseIn .creature)]] }, { field := [bear] }]
      [[.cast "Oubliette", .pick ["Bear"], .resolve, .cast "Tide"]] fun r => [("back", r.count .battlefield "Bear" == 1)],
    k "cards that can't enter the battlefield" [{ field := ench "Cage" [static (.cantEnter .creature [.graveyard])] :: wastes 1, graveyard := [bear, ench "Relic" []], hand := [sorcery "Rise" 1 [spell (.putOnto (.all .graveyard .owned) {})]] }, {}]
      [[.cast "Rise"]] fun r => [("only the enchantment", r.count .battlefield "Relic" == 1 && r.count .graveyard "Bear" == 1)],
    k "manifesting what can't enter face down" [{ field := ench "Lamp" [static (.cantEnter .faceDown [.library])] :: wastes 1, library := [bear], hand := [sorcery "Hide" 1 [spell (Act.manifest (.top .you 1))]] }, {}]
      [[.cast "Hide"]] fun r => [("it stays", r.count .library "Bear" == 1)] ]

private def exchanges : List Test :=
  [ k "exchanging hand and graveyard" [{ field := wastes 1, hand := [sorcery "Swap" 1 [spell (.exchangeZones .you .hand .graveyard)], bear], graveyard := [bear "Cub", bear "Fox"] }, {}]
      [[.cast "Swap"]] fun r => [("exchanged", r.count .hand "Cub" == 1 && r.count .hand "Fox" == 1 && r.count .graveyard "Bear" == 1)],
    k "exchanging an empty hand and a graveyard" [{ field := wastes 1, hand := [sorcery "Swap" 1 [spell (.exchangeZones .you .hand .graveyard)]], graveyard := [bear] }, {}]
      [[.cast "Swap"]] fun r => [("exchanged", r.count .hand "Bear" == 1)],
    k "exchanging cards that belong to different players" [{ field := wastes 1, hand := [sorcery "Trade" 1 [spell (.exchangeCards (.all .hand .creature) .hand (.all .graveyard .creature) .graveyard)], bear] }, { graveyard := [bear "Foe"] }]
      [[.cast "Trade"]] fun r => [("nothing", r.count .hand "Bear" == 1 && r.count .graveyard "Foe" == 1)],
    k "exchanging cards of one player" [{ field := wastes 1, hand := [sorcery "Trade" 1 [spell (.exchangeCards (.all .hand .creature) .hand (.all .graveyard .creature) .graveyard)], bear], graveyard := [bear "Cub"] }, {}]
      [[.cast "Trade"]] fun r => [("exchanged", r.count .graveyard "Bear" == 1 && r.count .hand "Cub" == 1)],
    k "exchanging a life total and a toughness" [{ field := [cr "Tree" 1 0 13, ench "Rite" [act [] (.exchangeLifeWith .you (.target 0) .toughness) [tgt mine]]] }, {}]
      [[.use "Rite", .pick ["Tree"]]] fun r => [("exchanged", r.life 0 == 13 && r.pt "Tree" == some (0, 20))],
    k "… when you can't lose life" [{ field := [cr "Tree" 1 0 13, ench "Rite" [act [] (.exchangeLifeWith .you (.target 0) .toughness) [tgt mine], static (.player .you .cantLoseLife)]] }, {}]
      [[.use "Rite", .pick ["Tree"]]] fun r => [("only the toughness", r.life 0 == 20 && r.pt "Tree" == some (0, 20))],
    k "choosing a party" [{ field := [cr "Priest" 1 1 1 [] [.cleric], cr "Monk" 1 1 1 [] [.cleric], cr "Mage" 1 1 1 [] [.wizard], bear] ++ wastes 1, hand := [sorcery "Stick" 1 [spell (.chooseParty .each >> .note 0 >> .sacrificeThose (field (.creature &&& ~~~(.is (.noted 0)))))]] }, { field := [cr "Thief" 1 1 1 [] [.rogue], bear "Foe"] }]
      [[.cast "Stick", .pick ["Monk"], .pick ["Mage"]], [.pick ["Thief"]]]
      fun r => [("the party stays", ["Monk", "Mage", "Thief"].all (r.count .battlefield · == 1)), ("the rest goes", ["Priest", "Bear", "Foe"].all (r.count .battlefield · == 0))] ]

private def searching : List Test :=
  let find (n : Amount := 1) : Card := sorcery "Find" 1 [spell (.search .you .creature n .hand)]
  let lib := [forest, forest, bear, forest, bear "Cub"]
  [ k "searching only the top of a library" [{ field := wastes 1, hand := [find 2], library := lib }, { field := [ench "Mind" [static (.player .opponents (.searchesTop 4))]] }]
      [[.cast "Find", .pick ["Bear", "Cub"]]] fun r => [("only one was there", r.count .hand "Bear" == 1 && r.count .hand "Cub" == 0)],
    k "searching several libraries" [{ field := wastes 1, hand := [sorcery "Gift" 1 [spell (.search .each .creature 1 .hand)]], library := [bear] }, { library := [bear "Cub"] }]
      [[.cast "Gift", .pick ["Bear"]], [.pick ["Cub"]]] fun r => [("each found one", r.count .hand "Bear" (some 0) == 1 && r.count .hand "Cub" (some 1) == 1)],
    k "searching for two things at once" [{ field := [ench "Echo" [whenever (.does .you .shuffle .any) (gain 1)]] ++ wastes 1, hand := [sorcery "Quest" 1 [spell (.searchMany .you [(.type .land, 1, .battlefield, true), (.creature, 1, .hand, false)])]], library := [bear, plains] }, {}]
      [[.cast "Quest", .pick ["Plains"], .pick ["Bear"]]] fun r => [("both", r.count .battlefield "Plains" == 1 && r.count .hand "Bear" == 1)],
    k "somebody else controls the search" [{ field := wastes 1, hand := [find], library := [bear, bear "Cub"] }, { field := [cr "Agent" 1 3 2 [static (.player .opponents .controlledWhileSearching)]] }]
      [[.cast "Find"], [.pick ["Cub"]]] fun r => [("they chose the Cub", r.count .hand "Cub" == 1)],
    k "controlling a player while something happens" [{ field := wastes 1, hand := [sorcery "Order" 1 [spell (.controlDuring .opponents (.discard .opponents 1))]] }, { hand := [bear, bear "Cub"] }]
      [[.cast "Order", .pick ["Cub"]], []] fun r => [("they discarded the Cub", r.count .graveyard "Cub" == 1)] ]

private def outsideTests : List Test :=
  let wish : Card := sorcery "Wish" 1 [spell (.wish .you .sorcery 1 .hand)]
  let buddy (d : DeckCond) : Card := cr "Buddy" 1 3 3 [static (.companion d)]
  let small : Card := bear "Small"
  let game (deck : List Card) (d : DeckCond) (hand : List Card := []) : Game :=
    { Game.start [(hand ++ deck, []), (List.replicate 40 (basic "Wastes" .plains), [])] {} [[buddy d]] with stage := .setup 0 }
  [ stage "a card from outside the game" [{ field := wastes 2, hand := [wish] }, {}] (outside 0 [bear, sorcery "Hope" 1 [spell (gain 5)]])
      [[.cast "Wish", .pick ["Hope"], .resolve, .cast "Hope"]] fun r => [("cast", r.life 0 == 25), ("in the game now", r.count .graveyard "Hope" == 1)],
    stage "found in the library and outside" [{ field := wastes 1, hand := [sorcery "Seek" 1 [spell (.findAnywhere .you .creature 2 >> .toHand it)]], library := [bear "In"] }, {}]
      (outside 0 [bear "Out"]) [[.cast "Seek", .pick ["Out"], .pick ["In"]]] fun r => [("both in hand", has r .hand "In" && has r .hand "Out"), ("nothing left behind", (r.game.player 0).outside.isEmpty)],
    stage "only a card of the right kind" [{ field := wastes 2, hand := [wish] }, {}] (outside 0 [bear])
      [[.cast "Wish", .pick ["Bear"]]] (unfinished := true) fun r => [("nothing", r.count .hand "Bear" == 0)],
    stage "a dungeon stays outside" [{ field := wastes 2, hand := [sorcery "Wish" 1 [spell (.wish .you .any 1 .hand)]] }, {}]
      (outside 0 [{ front := { name := "Crypt", line := { types := [.dungeon] } } }]) [[.cast "Wish"]] fun r => [("still there", (r.game.player 0).outside.length == 1)],
    stage "learning a Lesson" [{ field := wastes 2, hand := [sorcery "Study" 1 [spell Act.learn]] }, {}]
      (outside 0 [{ front := { name := "Lesson", manaCost := some [.generic 1], line := { types := [.sorcery], subtypes := [.spell .lesson] }, abilities := [spell (gain 5)] } }])
      [[.cast "Study", .no, .pick ["Lesson"], .resolve, .cast "Lesson"]] fun r => [("learned", r.life 0 == 25)],
    { name := "a companion", start := fun _ => game (List.replicate 60 small) (.each .creature (.stat .manaValue .le 2))
      script := [[.pick ["Buddy"], .wait .main1 true, .special "companion"], []]
      checks := fun r => [("revealed, but there was no mana", r.count .hand "Buddy" == 0 && (r.game.player 0).companion.isSome)] },
    { name := "a deck that doesn't fit the companion", start := fun _ => game (List.replicate 60 small) (.each .creature (.stat .manaValue .le 1))
      script := [[.pick ["Buddy"]], []], unfinished := true, checks := fun r => [("no companion", (r.game.player 0).companion.isNone)] },
    { name := "a companion that wants a bigger deck", start := fun _ => game (List.replicate 80 small) (.extraCards 20)
      script := [[.pick ["Buddy"]], []], checks := fun r => [("fits", (r.game.player 0).companion.isSome)] },
    { name := "a companion that wants different names", start := fun _ => game (List.replicate 60 small) (.differentNames .creature)
      script := [[.pick ["Buddy"]], []], unfinished := true, checks := fun r => [("doesn't fit", (r.game.player 0).companion.isNone)] },
    stage "putting a companion into your hand" [{ field := wastes 4 }, {}] (fun g => let g := outside 0 [buddy (.extraCards 0)] g
        g.modifyPlayer 0 fun q => { q with companion := q.outside.head? })
      [[.special "companion", .cast "Buddy"]] fun r => [("cast", r.count .battlefield "Buddy" == 1)],
    stage "only once" [{ field := wastes 7 }, {}] (fun g => let g := outside 0 [buddy (.extraCards 0)] g
        g.modifyPlayer 0 fun q => { q with companion := q.outside.head? })
      [[.special "companion", .special "companion"]] (unfinished := true) fun _ => [],
    { name := "instead of a mulligan", start := fun _ =>
        let powder := ench "Powder" [static (.whenMulligan (.consider (.all .hand .owned) >> .exile it >> .draw .you .thatMuch))]
        Game.start [(List.replicate 40 powder, []), (List.replicate 40 forest, [])]
      script := [[.yes, .wait .upkeep], []]
      checks := fun r => [("seven exiled, seven drawn", r.count .exile "Powder" == 7 && r.count .hand "Powder" ≥ 7)] },
    { name := "revealed from the opening hand", start := fun _ =>
        let elder := cr "Elder" 7 7 7 [static (.revealOpening (.delayed (.begins .upkeep .each) (Body.of (gain 3))))]
        Game.start [(List.replicate 40 elder, []), (List.replicate 40 forest, [])]
      script := [[.no, .yes, .no, .no, .no, .no, .no, .no, .wait .draw], [.wait .draw]]
      checks := fun r => [("gained 3 life", r.life 0 == 23)] } ]

private def lookAhead : List Test :=
  let next : Card := sorcery "Haste" 1 [spell (.nextSpell .creature [.has .haste, .modPT 1 1] .endOfTurn)]
  let fox : Card := cr "Fox" 1 2 2
  [ k "the next creature spell you cast" [{ field := wastes 4, hand := [next, sorcery "Hope" 1 [spell (gain 1)], fox, cr "Hen" 1 1 1] }, {}]
      [[.cast "Haste", .resolve, .cast "Hope", .resolve, .cast "Fox", .resolve, .cast "Hen"]] fun r => [("the Fox", r.pt "Fox" == some (3, 3) && r.has "Fox" .haste), ("not the Hen", r.pt "Hen" == some (1, 1))],
    k "spells changed as they're cast" [{ field := [ench "Forge" [static (.asCast .you .creature [.has .haste]), act [.sacrificeSelf] (gain 1)]] ++ wastes 1, hand := [fox] }, {}]
      [[.cast "Fox", .use "Forge"]] fun r => [("it keeps haste", r.has "Fox" .haste && r.count .battlefield "Forge" == 0)],
    k "an ability given to a permanent spell" [{ field := [ench "Forge" [static (.modifyIn .stack (.creature &&& .yours) [.has .flying])]] ++ wastes 1, hand := [fox] }, {}]
      [[.cast "Fox"]] fun r => [("the permanent has it", r.has "Fox" .flying)] ]

private def votes : List Test :=
  let poll : Card := sorcery "Poll" 1 [spell (.vote "cake" (gain 5) "death" (.loseLife .you 5))]
  let choice (n : Nat) : List Card := List.replicate n (ench "Valeyard" [static (.player .opponents (.extraDilemmas 1))])
  let dare : Card := sorcery "Dare" 1 [spell (Act.villainousChoice .opponents "pay" (.loseLife .current 2) "bow" (gain 7))]
  [ k "an additional vote" [{ field := [ench "Brago" [static (.player .you (.extraVotes 1))]] ++ wastes 1, hand := [poll] }, {}]
      [[.cast "Poll", .pick ["cake"], .pick ["cake"]], [.pick ["death"]]] fun r => [("two to one", r.life 0 == 25)],
    k "two villainous choices" [{ field := choice 1 ++ wastes 1, hand := [dare] }, {}] [[.cast "Dare"], [.pick ["pay"], .pick ["bow"]]] fun r => [("one of each", r.life 1 == 18 && r.life 0 == 27)] ]

private def enteringChoices : List Test :=
  let camp : Card := ench "Siege" [static (.replacement (.asEnters (.word ["Khans", "Dragons"]))),
    whenever (.begins .endStep .you) (gain 1) [] (.chosenWord "Khans"), whenever (.begins .endStep .you) (gain 10) [] (.chosenWord "Dragons")]
  let processor : Card := ench "Processor" [static (.replacement (.asEnters .anyAmountOfLife)), act [] (gain (.notedNumber .self))]
  let hydra : Card := cr "Hydra" 1 1 1 [static (.replacement (.asEntersBecomes [[.setPT (some 3) (some 3), .addAbility (kw .flying)], [.setPT (some 6) (some 6), .addAbility (kw .defender)]]))]
  let shifter : Card := cr "Shifter" 1 1 1 [kw .morph 0 (g 1), static (.replacement (.asTurnedFaceUp .creatureType)), selfHas [.addChosenType]]
  [ k "an anchor word" [{ field := wastes 1, hand := [camp] }, {}] [[.cast "Siege", .pick ["Dragons"], .wait .upkeep]] fun r => [("only the abilities with that word", r.life 0 == 30)],
    k "life paid as something enters" [{ field := wastes 1, hand := [processor] }, {}] [[.cast "Processor", .num 7, .resolve, .use "Processor", .resolve, .use "Processor"]]
      fun r => [("7 paid, 7 gained twice", r.life 0 == 27)],
    k "entering as one of several things" [{ field := wastes 1, hand := [hydra] }, {}] [[.cast "Hydra", .pick ["mode 1"]]] fun r => [("6/6 defender", r.pt "Hydra" == some (6, 6) && r.has "Hydra" .defender)],
    k "a choice as something is turned face up" [{ field := wastes 4, hand := [shifter] }, {}] [[.cast "Shifter" 1, .resolve, .faceUp "Shifter", .pick ["Elf"]]]
      fun r => [("an Elf", (r.named .battlefield "Shifter").any fun o => (r.game.env.chars o).hasSubtype (.creature .elf))] ]

private def shields : List Test :=
  let circle : Card := ench "Circle" [act (g 1) (.chooseSource (.color .red) >> .replace (.damage (.is .it &&& .color .red) none (some .you) none .preventNextTime) .endOfTurn)]
  let imp (n : String) : Card := MTG.Cards.creature n [.colored .red] { types := [.creature] } 2 2
  let ward' : Card := sorcery "Umbrella" 1 [spell (.eachObject (field mine) (.shield (.ref .current) (.damage .any (some .any) none none (.preventNext 1)) .endOfTurn))]
  let quake : Card := sorcery "Quake" 1 [spell (.damage .self (some (field .creature)) none 2)]
  let gem : Card := instant "Gem" 1 [spell (.replace (.andThen (.damage .any none (some .you) none (.preventNext 2)) (.draw .you .eventAmount)) .endOfTurn)]
  [ k "a source of your choice" [{ field := [imp "Imp", imp "Fiend"] }, { field := circle :: wastes 1 }]
      [[.attack ["Imp", "Fiend"], .wait .main2], [.wait .declareAttackers, .use "Circle", .pick ["Fiend"]]] fun r => [("one was prevented", r.life 1 == 18)],
    k "a source that isn't red any more" [{ field := [imp "Imp"] }, { field := circle :: wastes 2, hand := [instant "Bleach" 1 [spell (.modify T [.setColors [.white]]) [tgt .creature]]] }]
      [[.attack ["Imp"], .wait .main2], [.wait .declareAttackers, .use "Circle", .resolve, .cast "Bleach", .pick ["Imp"]]] fun r => [("not prevented", r.life 1 == 18)],
    k "a spell that becomes a permanent" [{ field := wastes 1 ++ [plains], hand := [cr "Fury" 1 3 3 [etb (damageEach .opponents 2)]] }, { field := [ench "Circle" [act (g 1) (.chooseSource .any >> .replace (.damage (.is .it) none (some .you) none .preventNextTime) .endOfTurn)]] ++ wastes 1 }]
      [[.cast "Fury"], [.use "Circle", .pick ["Fury"]]] fun r => [("its damage was prevented", r.life 1 == 20)],
    k "a shield for each creature" [{ field := [bear, bear "Cub"] ++ wastes 2, hand := [ward', quake] }, {}] [[.cast "Umbrella", .resolve, .cast "Quake"]]
      fun r => [("both survive", r.count .battlefield "Bear" == 1 && r.count .battlefield "Cub" == 1)],
    k "when damage is prevented" [{ field := [bear, ench "Joy" [whenever (.damagePrevented .any (some .creature) none) (gain .eventAmount)]] ++ wastes 2, hand := [ward', quake] }, {}]
      [[.cast "Umbrella", .resolve, .cast "Quake"]] fun r => [("1 life", r.life 0 == 21)],
    k "drawing cards for prevented damage" [{ field := wastes 1, hand := [gem], library := [bear, bear "Cub"] }, { field := wastes 1, hand := [bolt "Bolt" 3] }]
      [[.cast "Gem"], [.resolve, .cast "Bolt", .pick ["player 0"]]] fun r => [("1 damage, 2 cards", r.life 0 == 19 && r.handSize 0 == 2)] ]

private def madness : List Test :=
  let corpse : Card := cr "Corpse" 1 3 3 [.keyword { kind := .madness, cost := g 5 }]
  let grave : Card := ench "Vessel" [whenever (.discards .you .creature) (.toBattlefield (.ref .eventCard))]
  [ k "a card discarded for madness is found later" [{ field := grave :: ench "Pit" [act [] (.discard .you 1)] :: [], hand := [corpse] }, {}]
      [[.use "Pit"]] fun r => [("returned", r.count .battlefield "Corpse" == 1)] ]

def choiceTests : List Test := chosenByOthers ++ retargeting ++ flashes ++ specialActions ++ faceDownExile ++
  moving ++ exchanges ++ searching ++ outsideTests ++ lookAhead ++ votes ++ enteringChoices ++ shields ++ madness

end MTG.Test
