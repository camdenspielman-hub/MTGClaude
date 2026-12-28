import MTG.Test.Made

/-!
# Looking back at the turn

`Amount.happened` counts events of the current turn with the characteristics that things had then.
-/

namespace MTG.Test
open MTG.Cards MTG.Test.Made Filter

private def gain (n : Amount) : Effect := .gainLife .you n

/-- Does something for {0} if this has happened at least `n` times this turn. -/
private def judge (t : Trigger) (n : Nat := 1) (as : List Ability := []) : Card :=
  cr "Judge" 1 1 9 (act [] (.whenC (.cmp (.happened t) .ge n) (gain 5)) :: as)

private def golem : Card := { front := { name := "Golem", manaCost := some [.generic 1], line := { types := [.artifact, .creature] }, power := some 2, toughness := some 2 } }

private def seen (r : Result) : List Chars := r.game.battlefield.map r.game.env.chars

def past : List Test := [
  k "nothing has happened yet" [{ field := [judge (.leaves yours)] }, {}] [[.use "Judge"]] fun r => [("no life", r.life 0 == 20)],
  k "a permanent left under your control" [{ field := [judge (.leaves yours), cr "Bear" 1 2 2] ++ wastes 1, hand := [kill] }, {}]
    [[.cast "Kill", .pick ["Bear"], .resolve, .use "Judge"]] fun r => [("life", r.life 0 == 25)],
  k "an opponent's permanent is another matter" [{ field := [judge (.leaves yours)] ++ wastes 1, hand := [kill] }, { field := [cr "Bear" 1 2 2] }]
    [[.cast "Kill", .pick ["Bear"], .resolve, .use "Judge"]] fun r => [("no life", r.life 0 == 20)],
  k "what entered counts as what it was then" [{ field := [judge (.enters (artifact &&& yours)), doer "Smith" (.modify T [.setTypes [.creature]]) [tgt .creature]] ++ wastes 2, hand := [golem] }, {}]
    [[.cast "Golem", .resolve, .use "Smith", .pick ["Golem"], .resolve, .use "Judge"]] fun r => [("life", r.life 0 == 25), ("no artifact now", (seen r).all fun c => c.name != "Golem" || !c.hasType .artifact)],
  k "what it became later doesn't count" [{ field := [judge (.enters (artifact &&& yours)), doer "Smith" (.modify T [.addTypes [.artifact]]) [tgt .creature]] ++ wastes 2, hand := [cr "Bear" 1 2 2] }, {}]
    [[.cast "Bear", .resolve, .use "Smith", .pick ["Bear"], .resolve, .use "Judge"]] fun r => [("no life", r.life 0 == 20), ("artifact now", (seen r).any fun c => c.name == "Bear" && c.hasType .artifact)],
  k "who controlled it then counts" [{ field := [judge (.enters (.creature &&& yours)), doer "Envoy" (.modify T [.control (.target 1)] .forever) [tgt .creature, tgtOpponent]] ++ wastes 2, hand := [cr "Bear" 1 2 2] }, {}]
    [[.cast "Bear", .resolve, .use "Envoy", .pick ["Bear"], .resolve, .use "Judge"]] fun r => [("life", r.life 0 == 25), ("given away", (seen r).any fun c => c.name == "Bear" && c.controller == 1)],
  k "each time counts" [{ field := [judge (.casts .you (~~~creature)) 2] ++ wastes 2, hand := [bolt, bolt "Zap"] }, {}]
    [[.cast "Bolt", .pick ["player 1"], .resolve, .use "Judge", .resolve, .cast "Zap", .pick ["player 1"], .resolve, .use "Judge"]] fun r => [("the second time only", r.life 0 == 25)],
  k "back to hand from the battlefield" [{ field := [judge (.goes (.ownedBy .you) (some .battlefield) (some .hand)), cr "Bear" 1 2 2, doer "Tide" (.toHand (.ref (.target 0))) [tgt .creature]] ++ wastes 1 }, {}]
    [[.use "Tide", .pick ["Bear"], .resolve, .use "Judge"]] fun r => [("life", r.life 0 == 25)],
  k "a card left your graveyard" [{ field := [judge (.goes (.ownedBy .you) (some .graveyard) none), doer "Digger" (.exile (.ref (.target 0))) [tgtIn .graveyard .any]] ++ wastes 1, graveyard := [cr "Bear" 1 2 2] }, {}]
    [[.use "Digger", .pick ["Bear"], .resolve, .use "Judge"]] fun r => [("life", r.life 0 == 25)],
  k "leaving a graveyard triggers with what the card was there" [{ field := [cr "Ghoul" 1 1 1 [whenever (.goes (.creature &&& .ownedBy .you) (some .graveyard) none) (gain 2)], doer "Digger" (.toHand (.ref (.target 0))) [tgtIn .graveyard .any]] ++ wastes 2, graveyard := [cr "Bear" 1 2 2, bolt] }, {}]
    [[.use "Digger", .pick ["Bear"], .resolve, .use "Digger", .pick ["Bolt"]]] fun r => [("the creature card only", r.life 0 == 22)],
  k "one or more at once" [{ field := [cr "Ghoul" 1 1 1 [whenever (.oneOrMore (.goes (.ownedBy .you) (some .graveyard) none)) (gain 2)], doer "Digger" (.exileGraveyard .you)] ++ wastes 1, graveyard := [cr "Bear" 1 2 2, bolt] }, {}]
    [[.use "Digger"]] fun r => [("once", r.life 0 == 22)],
  k "a new turn, a clean slate" [{ field := [judge (.leaves yours), cr "Bear" 1 2 2] ++ wastes 1, hand := [kill] }, {}]
    [[.cast "Kill", .pick ["Bear"], .wait .upkeep true, .use "Judge"]] fun r => [("no life", r.life 0 == 20)] ]

end MTG.Test
