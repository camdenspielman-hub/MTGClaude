import MTG.Test.Made

/-!
# Details

Merged permanents, timestamps, linked abilities, what happens before the game, and players who have left.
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

private def merged : List Test :=
  let horn : Card := cr "Horn" 5 6 6 [kw .mutate 0 (g 2), kw .flying] [.beast]
  let host : Card := cr "Host" 1 2 2 [kw .vigilance] [.beast]
  let face (name : String) (n : Int) : Face :=
    { name, power := some n, toughness := some n, line := { types := [.creature], subtypes := [.creature .beast] } }
  let two (l : Layout) : Card := { front := { face "Day" 1 with manaCost := some [.generic 1] }, back := some (face "Night" 4), layout := l }
  let turn : Card := sorcery "Turn" 1 [spell (.transform T >> .flip T) [tgt .creature]]
  let lead (o : Nat → Bool) (g : Game) : Game := { g with objs := g.objs.map fun ob => { ob with isCommander := o ob.id } }
  let isNamed (n : String) (g : Game) : Game := lead (fun o => (g.obj o).card.front.name == n) g
  let mutating := [Say.cast "Horn" 1, .pick ["Host"]]
  [ k "a merged permanent transforms" [{ field := two .transforming :: wastes 3, hand := [horn, turn] }, {}]
      [[.cast "Horn" 1, .pick ["Day"], .pick ["on the bottom"], .cast "Turn", .pick ["Day"]]]
      fun r => [("the other face, with flying", r.pt "Night" == some (4, 4) && r.has "Night" .flying)],
    k "a merged permanent transforms underneath" [{ field := two .transforming :: wastes 3, hand := [horn, turn] }, {}]
      [[.cast "Horn" 1, .pick ["Day"], .pick ["on top"], .cast "Turn", .pick ["Horn"]]]
      fun r => [("still a Horn", r.pt "Horn" == some (6, 6))],
    k "a merged permanent is flipped" [{ field := two .flip :: wastes 3, hand := [horn, turn] }, {}]
      [[.cast "Horn" 1, .pick ["Day"], .pick ["on the bottom"], .cast "Turn", .pick ["Day"]]]
      fun r => [("flipped, with flying", r.pt "Night" == some (4, 4) && r.has "Night" .flying)],
    k "merging with a face-down permanent" [{ field := [ench "Eye" [whenever (.turnedFaceUp .any) (gain 1)]] ++ wastes 3, hand := [horn], library := [cr "Host" 1 2 2 [kw .vigilance] [.beast]] }, {}]
      [[.wait .main2, .cast "Horn" 1, .pick ["Host"]]] (unfinished := true) fun r => [("nothing to merge with", r.count .battlefield "Horn" == 0)],
    stage "putting a card on a face-down permanent" [{ field := host :: ench "Eye" [whenever (.turnedFaceUp .any) (gain 1)] :: wastes 3, hand := [horn] }, {}]
      (fun g => { g with objs := g.objs.map fun ob => if ob.card.front.name == "Host" then { ob with faceDown := true } else ob })
      [[.use "Eye"]] (unfinished := true) fun _ => [],
    stage "a commander in a merged permanent" [{ field := host :: wastes 2, hand := [horn] }, {}] (isNamed "Host")
      [mutating ++ [.pick ["on top"], .attack ["Horn"], .wait .endCombat]]
      fun r => [("commander damage", ((r.game.player 1).commanderDamage.map (·.2)) == [6] && ((r.game.player 1).commanderDamage.map (·.1.2)) == ["Host"])],
    stage "only the commander goes to the command zone" [{ field := host :: wastes 3, hand := [horn, instant "Lift" 1 [spell (.toHand T) [tgt .creature]]] }, {}] (isNamed "Horn")
      [mutating ++ [.pick ["on top"], .cast "Lift", .pick ["Horn"], .yes]]
      fun r => [("one each", r.count .command "Horn" == 1 && r.count .hand "Host" == 1)],
    stage "a token on top of a card" [{ field := host :: wastes 3, hand := [horn, sorcery "Census" 1 [spell (gain (.count (field .token)))]] }, {}] id
      [[.cast "Horn" 1, .pick ["Host"], .pick ["on top"], .cast "Census"]] fun r => [("not a token", r.life 0 == 20)],
    k "… that is a copy" [{ field := host :: ench "Twin" [whenever (.casts .you .creature) (.copySpell .event 1)] :: wastes 3, hand := [horn, sorcery "Census" 1 [spell (gain (.count (field .token)))]] }, {}]
      [[.cast "Horn" 1, .pick ["Host"], .pick ["on top"], .pick ["on the bottom"], .cast "Census"]]
      fun r => [("a token now", r.life 0 == 21)] ]

private def timestamps : List Test :=
  let strip : Card := sorcery "Strip" 1 [spell (.modify T [.loseAllAbilities] .endOfTurn) [tgt .creature]]
  let feather : Card := sorcery "Feather" 1 [spell (.putCounters T (.keyword .flying) 1) [tgt .creature]]
  let humility (n : String) (x : Int) : Card := ench n [static (.modify .creature [.setPT (some (.lit x)) (some (.lit x))])]
  let rise : Card := sorcery "Rise" 1 [spell (.putOnto (.all .graveyard .owned) {})]
  [ k "a keyword counter put there before" [{ field := bear :: wastes 2, hand := [strip, feather] }, {}]
      [[.cast "Feather", .pick ["Bear"], .resolve, .cast "Strip", .pick ["Bear"]]] fun r => [("lost", !r.has "Bear" .flying)],
    k "a keyword counter put there after" [{ field := bear :: wastes 2, hand := [strip, feather] }, {}]
      [[.cast "Strip", .pick ["Bear"], .resolve, .cast "Feather", .pick ["Bear"]]] fun r => [("flying", r.has "Bear" .flying)],
    k "one more counter of the same kind" [{ field := bear :: wastes 3, hand := [strip, feather, feather] }, {}]
      [[.cast "Feather", .pick ["Bear"], .resolve, .cast "Strip", .pick ["Bear"], .resolve, .cast "Feather", .pick ["Bear"]]] fun r => [("flying again", r.has "Bear" .flying)],
    k "the order of permanents that enter together" [{ field := bear :: wastes 1, graveyard := [humility "One" 1, humility "Seven" 7], hand := [rise] }, {}]
      [[.cast "Rise", .pick ["Seven", "One"]]] fun r => [("One came last", r.pt "Bear" == some (1, 1))],
    k "the other order" [{ field := bear :: wastes 1, graveyard := [humility "One" 1, humility "Seven" 7], hand := [rise] }, {}]
      [[.cast "Rise", .pick ["One", "Seven"]]] fun r => [("Seven came last", r.pt "Bear" == some (7, 7))],
    k "the active player's permanents are earlier" [{ field := bear :: wastes 1, graveyard := [humility "One" 1], hand := [sorcery "Rise" 1 [spell (.putOnto (.all .graveyard .any) { underYou := false })]] }, { graveyard := [humility "Seven" 7] }]
      [[.cast "Rise"]] fun r => [("Seven came last", r.pt "Bear" == some (7, 7))],
    k "an effect that changes something as it enters" [{ field := wastes 1, graveyard := [cr "Shape" 1 1 1 [selfHas [.setPT (some 5) (some 5)]]], hand := [sorcery "Rise" 1 [spell (.putOnto T { mods := [.setPT (some 2) (some 2)] }) [tgtIn .graveyard .creature]]] }, {}]
      [[.cast "Rise", .pick ["Shape"]]] fun r => [("the effect is later", r.pt "Shape" == some (2, 2))] ]

private def linked : List Test :=
  let hole : Card := ench "Hole" [static (.replacement (.goesElsewhere .creature (some .battlefield) .graveyard .exile .top)),
    act [] (gain (.count (.all .exile (.exiledWith .self)))), act [.sacrificeSelf] (.toBattlefield (.all .exile (.exiledWith .self)))]
  let slay (n : Nat) : Card := instant "Slay" n [spell (.destroy T) [tgt .creature]]
  let nest : Card := ench "Nest" [act (g 1) (make 1 (tok "Bird" [.blue] [.bird] 1 1)), act [] (pump (field (.madeWith .self)) 1 1)]
  let gift (n : String) (z : Nat) : Card := ench n [static (.modify (.creature &&& .yours) [.addAbility (act (g 1) (.exile (.top .you 1))), .addAbility (act [] (gain (.mul (.lit z) (.count (.all .exile (.exiledWith .self))))))])]
  [ k "exiled by a replacement effect" [{ field := hole :: wastes 1, hand := [slay 1] }, { field := [bear] }] [[.cast "Slay", .pick ["Bear"], .resolve, .use "Hole"]]
      fun r => [("one card", r.life 0 == 21)],
    k "returned after a replacement effect" [{ field := hole :: wastes 1, hand := [slay 1] }, { field := [bear] }] [[.cast "Slay", .pick ["Bear"], .resolve, .use "Hole" 1]]
      fun r => [("back", r.count .battlefield "Bear" == 1)],
    k "created with something" [{ field := nest :: wastes 2, hand := [sorcery "Flock" 1 [spell (make 1 (tok "Finch" [.blue] [.bird] 1 1))]] }, {}]
      [[.use "Nest", .resolve, .cast "Flock", .resolve, .use "Nest" 1]] fun r => [("only its own token", r.pt "Bird" == some (2, 2) && r.pt "Finch" == some (1, 1))],
    k "pairs of linked abilities from different objects" [{ field := [bear, gift "Left" 1, gift "Right" 10] ++ wastes 3 }, {}]
      [[.use "Bear" 0, .resolve, .use "Bear" 1, .resolve, .use "Bear" 3]] fun r => [("each looks only at its own", r.life 0 == 21)],
    k "a card discarded, then exiled with it" [{ field := [ench "Well" [act [] (.exile (.top .you 1)), act [] (gain (.count (.all .exile (.exiledWith .self))))]] }, {}]
      [[.use "Well", .resolve, .use "Well", .resolve, .use "Well" 1]] fun r => [("two", r.life 0 == 22)] ]

private def replaced : List Test :=
  let rest : Card := ench "Peace" [static (.replacement (.goesElsewhere .creature (some .battlefield) .graveyard .exile .top))]
  let phoenix : Card := cr "Phoenix" 1 2 2 [.static (.replacement (.goesElsewhere .self none .graveyard .hand .top)) .always everywhere]
  let night : Card := { front := { name := "Dawn", manaCost := some [.generic 1], power := some 1, toughness := some 1, line := { types := [.creature] } }, layout := .transforming
                        back := some { name := "Dusk", power := some 4, toughness := some 4, line := { types := [.creature] }, abilities := [entersWith 1] } }
  let shroud : Card := { front := { name := "Shroud", manaCost := some [.generic 1], line := { types := [.enchantment], subtypes := [.enchantment .aura] }
                                    abilities := [.enchant .creature, whenever (.dies (.is .attached)) (.toHand (.ref .selfCard))] } }
  let slay : Card := instant "Slay" 1 [spell (.destroy T) [tgt .creature]]
  [ k "the owner chooses between replacement effects" [{ field := [phoenix, rest] ++ wastes 1, hand := [slay] }, {}] [[.cast "Slay", .pick ["Phoenix"], .pick ["Peace"]]] fun r => [("exiled", r.count .exile "Phoenix" == 1)],
    k "… and may choose the other" [{ field := [phoenix, rest] ++ wastes 1, hand := [slay] }, {}] [[.cast "Slay", .pick ["Phoenix"], .pick ["Phoenix"]]] fun r => [("in hand", r.count .hand "Phoenix" == 1)],
    k "a back face that enters" [{ field := ench "Gloom" [static (.replacement (.entersBackUp (.creature &&& .yours)))] :: wastes 1, hand := [night] }, {}] [[.cast "Dawn"]]
      fun r => [("with its own counter", r.pt "Dusk" == some (5, 5))],
    k "an Aura comes back when its creature dies" [{ field := bear :: wastes 2, hand := [shroud, slay] }, {}] [[.cast "Shroud", .pick ["Bear"], .resolve, .cast "Slay", .pick ["Bear"]]]
      fun r => [("in hand", r.count .hand "Shroud" == 1)],
    k "a choice that was never made" [{ field := bear :: wastes 1, hand := [sorcery "Dye" 1 [spell (.modify T [.isChosenColor, .addChosenType] .endOfTurn) [tgt .creature]]] }, {}] [[.cast "Dye", .pick ["Bear"]]]
      fun r => [("nothing changes", (r.named .battlefield "Bear").all fun o => (r.game.env.chars o).colors == [.green])] ]

private def beforeTheGame : List Test :=
  let vault : Card := ench "Vault" [static (.beforeShuffle (.exile (.ref .self))), act [] (gain (.count (.all .exile .exiledWithNamesake)))]
  let piper : Card := cr "Piper" 1 3 3 [.static (.beforeGame .color) .always [.command], .static (.defines [.isChosenColor]) .always everywhere]
  let gift : Card := { front := { name := "Doom", manaCost := some [.generic 1], line := { types := [.enchantment], subtypes := [.enchantment .aura] }
                                  abilities := [.enchant .creature, kw .morph 0 (g 1), static (.replacement (.asTurnedFaceUp .host)), attachedGets 3 3] } }
  [ { name := "before the first shuffle", start := fun _ => Game.start [(List.replicate 40 vault, []), (List.replicate 40 forest, [])]
      script := [[.yes, .yes, .no], []], checks := fun r => [("two cards exiled", r.count .exile "Vault" == 2)] },
    { name := "a color chosen before the game", start := fun _ => Game.start [(List.replicate 60 forest, [piper]), (List.replicate 60 forest, [])] { commander := true }
      script := [[.pick ["blue"], .wait .main1 true, .play "Forest", .cast "Piper"], []]
      checks := fun r => [("a blue Piper", (r.named .battlefield "Piper").any fun o => (r.game.env.chars o).colors == [.blue])] },
    k "an Aura that is turned face up" [{ field := bear :: wastes 4, hand := [gift] }, {}] [[.cast "Doom" 1, .resolve, .faceUp "Doom", .pick ["Bear"]]] fun r => [("attached", r.pt "Bear" == some (5, 5))],
    k "… and isn't attached" [{ field := bear :: wastes 4, hand := [gift] }, {}] [[.cast "Doom" 1, .resolve, .faceUp "Doom", .pick []]] fun r => [("in the graveyard", r.count .graveyard "Doom" == 1)] ]

private def gone : List Test :=
  let curse : Card := instant "Hex" 1 [spell (.modify T [.modPT (-1) 0] .untilYourNextTurn) [tgt .creature]]
  let doom (e : Effect) : Card := sorcery "Doom" 1 [spell (.loseGame (.target 0) >> e) [tgtOpponent]]
  let three (e : Effect) : List Side := [{ field := wastes 1, hand := [doom e] }, { life := 13 }, {}]
  [ k "a player who has left doesn't pay" (three (.mayPay (.target 0) [] (gain 1) (gain 2))) [[.cast "Doom", .pick ["player 1"]]] fun r => [("not paid", r.life 0 == 22)],
    k "the last life total of a player who has left" (three (gain (.life (.target 0)))) [[.cast "Doom", .pick ["player 1"]]] fun r => [("13 more", r.life 0 == 33)],
    k "a choice nobody is there to make" (three (.choose (.target 0) "a" (gain 1) "b" (gain 2))) [[.cast "Doom", .pick ["player 1"]], [], [.pick ["b"]]] fun r => [("the next player chose", r.life 0 == 22)],
    k "until the next turn of a player who has left" [{ field := [bear] }, { field := wastes 1, hand := [curse] }, {}]
      [[.wait .main2], [.cast "Hex", .pick ["Bear"], .resolve, .special "concede"]] fun r => [("still smaller", r.pt "Bear" == some (1, 2))],
    k "… when that turn would have begun" [{ field := [bear] }, { field := wastes 1, hand := [curse] }, {}]
      [[], [.cast "Hex", .pick ["Bear"], .resolve, .special "concede"], [.wait .upkeep true]] fun r => [("over", r.pt "Bear" == some (2, 2))],
    k "leaving during your own turn" [{ field := [bear] }, {}, {}] [[.special "concede"], [.wait .main2], []] fun r => [("the turn goes on without them", r.game.turn == 5 && r.game.active == 0)],
    k "remembered with its counters" [{ field := cr "Hydra" 1 2 2 [whenever (.dies .self) (gain (.counters .p1p1 .event))] :: wastes 2, hand := [sorcery "Grow" 1 [spell (.putCounters T .p1p1 2) [tgt .creature]], sorcery "Rot" 1 [spell (.putCounters T .m1m1 4) [tgt .creature]]] }, {}]
      [[.cast "Grow", .pick ["Hydra"], .resolve, .cast "Rot", .pick ["Hydra"]]] fun r => [("two of them", r.life 0 == 22), ("dead", has r .graveyard "Hydra")],
    k "a spell that doesn't target it any more" [{ field := [bear, ench "Shield" [act [] (.counterSpell T) [tgtSpell (.targeting (.creature &&& .yours))]]] ++ wastes 1, hand := [instant "Save" 1 [spell (.toHand T) [tgt .creature]]] },
        { field := bear "Cub" :: wastes 1, hand := [instant "Both" 1 [spell (.destroy T >> .destroy T2) [tgt .creature, tgt .creature]]] }]
      [[.use "Shield", .resolve, .cast "Save", .pick ["Bear"]], [.cast "Both", .pick ["Bear"], .pick ["Cub"]]]
      fun r => [("not countered", has r .graveyard "Cub"), ("saved", has r .hand "Bear")],
    k "fateseal" [{ field := wastes 1, hand := [sorcery "Fate" 1 [spell (Act.fateseal 3)]] }, { library := [bear "A", bear "B", bear "C"] }]
      [[.cast "Fate", .pick ["B"], .pick ["C", "A"]]] fun r => [("C, then A", (((r.game.player 1).library.take 2).map fun o => (r.game.obj o).card.front.name) == ["C", "A"])] ]

def detailTests : List Test := merged ++ timestamps ++ linked ++ replaced ++ beforeTheGame ++ gone

end MTG.Test
