import MTG.Test.Made

/-!
# Hidden information

What each player knows about hands, libraries and face-down cards.  Every other scenario checks as well that
nobody is offered a card they can't see.
-/

namespace MTG.Test
open MTG MTG.Cards MTG.Test.Made
open Filter

private def ench (name : String) (as : List Ability) : Card :=
  card name [.generic 1] { types := [.enchantment] } as

private def ox : Card := cr "Ox" 1 1 9
private def elk : Card := cr "Elk" 1 3 3
private def yak : Card := cr "Yak" 1 4 2
private def look (e : Effect) (ts : List TargetSpec := []) : Card := sorcery "Look" 1 [spell e ts]
private def me : Side := { field := wastes 1, library := [ox, elk, yak, bear] }

/-- What a player knows about the first cards of a library. -/
private def top (r : Result) (p : PlayerId) (n : Nat) (owner : PlayerId := 0) : List String :=
  (r.seenBy p .library owner).take n

private def zones : List Test :=
  [ k "hands and libraries are hidden" [{ me with hand := [bear, bolt], graveyard := [kill] }, { hand := [elk], field := [yak] }] [] fun r =>
      [("your hand", r.seenBy 0 .hand 0 == ["Bear", "Bolt"]), ("its size", r.seenBy 1 .hand 0 == ["", ""]), ("not your own library", top r 0 2 == ["", ""]),
       ("graveyard", r.seenBy 1 .graveyard 0 == ["Kill"]), ("battlefield", r.seenBy 0 .battlefield 1 == ["Yak"]), ("the size of a library", (r.seenBy 1 .library 0).length == 20)],
    k "a card that was somewhere public" [{ field := wastes 1, hand := [look (.toHand (.ref (.target 0))) [tgt .creature]] }, { field := [bear], hand := [ox] }]
      [[.cast "Look", .pick ["Bear"]]] fun r => [("is known in the hand", r.seenBy 0 .hand 1 == ["Bear", ""])],
    k "revealing a hand" [{ field := wastes 1, hand := [look (.revealHand .opponents)] }, { hand := [ox, elk] }] [[.cast "Look", .wait .upkeep]] fun r =>
      [("what was there, not what was drawn since", r.seenBy 0 .hand 1 == ["Ox", "Elk", ""]), ("only the opponent's", r.seenBy 1 .hand 0 == [])],
    k "which of several revealed cards went back is hidden" [{ field := wastes 1, hand := [look (.revealHand .opponents >> .as .opponents (.chooseObjects .you .hand .owned 1 1 >> .toLibrary (.ref .it) .top))] }, { hand := [ox, elk, yak] }]
      [[.cast "Look"], [.pick ["Elk"]]] fun r => [("nothing is certain", r.seenBy 0 .hand 1 == ["", ""] && top r 0 1 1 == [""]), ("but the owner knows", top r 1 2 1 == ["Elk", ""])] ]

private def libraries : List Test :=
  [ k "scry: only you know" [{ me with hand := [look (.scry 2)] }, {}] [[.cast "Look", .pick ["Elk"]]] fun r =>
      [("the top", top r 0 2 == ["Ox", ""]), ("the bottom", (r.seenBy 0 .library 0).getLast? == some "Elk"), ("not the opponent", (r.seenBy 1 .library 0).all (· == ""))],
    k "after shuffling nobody knows anything" [{ me with hand := [look (.scry 2 >> .shuffle .you)] }, {}] [[.cast "Look"]] fun r => [("nothing", (r.seenBy 0 .library 0).all (· == ""))],
    k "searching: a card of a certain kind is revealed" [{ me with hand := [look (.search .you .creature 1 .hand)] }, {}] [[.cast "Look", .pick ["Elk"]]] fun r => [("Elk", r.seenBy 1 .hand 0 == ["Elk"])],
    k "searching: any card at all isn't" [{ me with hand := [look (.search .you .any 1 .hand)] }, {}] [[.cast "Look", .pick ["Elk"]]] fun r => [("hidden", r.seenBy 1 .hand 0 == [""]), ("known to you", r.seenBy 0 .hand 0 == ["Elk"])],
    k "a card found and put on top stays there" [{ me with hand := [look (.searchToTop .creature)] }, {}] [[.cast "Look", .pick ["Yak"]]] fun r => [("everyone knows", top r 1 2 == ["Yak", ""] && top r 0 2 == ["Yak", ""])],
    k "digging: what you take is revealed, the rest is at the bottom" [{ me with hand := [look (.dig 3 .creature 1)] }, {}] [[.cast "Look", .pick ["Elk"]]] fun r =>
      [("in hand", r.seenBy 1 .hand 0 == ["Elk"]), ("random order", (r.seenBy 0 .library 0).all (· == ""))],
    k "… unless you decide the order" [{ me with hand := [look (.dig 3 .any 1 (pos := .bottom))] }, {}] [[.cast "Look", .pick ["Elk"], .pick ["Yak", "Ox"]]] fun r =>
      [("the opponent knows nothing", r.seenBy 1 .hand 0 == [""] && (r.seenBy 1 .library 0).all (· == "")), ("you know the bottom", (r.seenBy 0 .library 0).drop 17 == ["Yak", "Ox"])],
    k "revealing until something turns up" [{ field := wastes 1, hand := [look (.revealUntil .you .land .hand .library)], library := [ox, elk, forest] }, {}] [[.cast "Look"]] fun r =>
      [("the land", r.seenBy 1 .hand 0 == ["Forest"]), ("the rest is at the bottom in a random order", (r.seenBy 1 .library 0).all (· == ""))],
    k "two cards from a graveyard to the top" [{ field := wastes 1, hand := [look (.toLibrary (.all .graveyard .creature) .top)], graveyard := [ox, elk] }, {}] [[.cast "Look", .pick ["Elk", "Ox"]]] fun r =>
      [("their owner knows the order", top r 0 2 == ["Elk", "Ox"]), ("the opponent doesn't", top r 1 2 == ["", ""])],
    k "one card from a graveyard to the top" [{ field := wastes 1, hand := [look (.toLibrary (.all .graveyard .creature) .top)], graveyard := [ox] }, {}] [[.cast "Look"]] fun r => [("everyone knows", top r 1 2 == ["Ox", ""])],
    k "a clash shows the top cards" [{ me with hand := [look (.clash .skip)] }, { library := [yak] }] [[.cast "Look"]] fun r => [("both", top r 1 1 == ["Ox"] && top r 0 1 1 == ["Yak"])],
    k "somebody else looks at the top of your library" [{ field := wastes 1, hand := [look (.fateseal 2)] }, { library := [ox, elk] }] [[.cast "Look", .pick []]] fun r =>
      [("they know it", top r 0 2 1 == ["Ox", "Elk"]), ("you don't", top r 1 2 1 == ["", ""])] ]

private def tops : List Test :=
  let court : Card := ench "Court" [static (.player .you .topRevealed)]
  let menagerie : Card := ench "Glass" [static (.player .you .lookAtTop)]
  let kitten : Card := cr "Kitten" 1 1 1
  -- drawing a card is part of paying mana
  let lens : Card := ench "Lens" [whenever (.tapsForMana .you .land) (.addMana (.exactly [.colorless]) >> .draw .you 1)]
  let seenAt (r : Result) (i : Nat) (p : PlayerId := 0) : Option String := (r.views[i]?.map fun v => ((cardsSeen (v ()) .library p).head?).getD "none")
  [ k "playing with the top card revealed" [{ me with field := court :: wastes 1, hand := [look (.draw .you 1)] }, {}] [[.cast "Look"]] fun r =>
      [("the next card", top r 1 2 == ["Elk", ""] && top r 0 2 == ["Elk", ""]), ("the card drawn", r.seenBy 1 .hand 0 == ["Ox"])],
    k "looking at the top card any time" [{ me with field := menagerie :: wastes 1, hand := [look (.draw .you 1)] }, {}] [[.cast "Look"]] fun r =>
      [("you", top r 0 2 == ["Elk", ""]), ("nobody else", top r 1 2 == ["", ""] && r.seenBy 1 .hand 0 == [""])],
    k "it's revealed at once, in the middle of an effect" [{ me with field := court :: wastes 1, hand := [look (.draw .you 1 >> .discard .you 1), kitten] }, {}] [[.cast "Look", .pick ["Kitten"]]] fun r =>
      [("while choosing what to discard", seenAt r 0 == some "Elk")],
    k "but not while a spell is being cast" [{ me with field := [court, lens, kitten, bear] ++ wastes 1, hand := [card "Pay" [.generic 2] { types := [.sorcery] } [static (.additionalCost [.sacrifice 1 .creature]), spell (.gainLife .you 1)]] }, {}]
      [[.cast "Pay", .pick ["Kitten"]]] fun r => [("cast", r.life 0 == 21), ("while choosing what to sacrifice", seenAt r 0 == some ""),
        ("afterwards", top r 1 1 == ["Elk"] && r.seenBy 0 .hand 0 == ["Ox"])],
    k "a card drawn while a spell is being cast stays face down" [{ me with field := [lens, kitten, bear] ++ wastes 1, hand := [card "Pay" [.generic 2] { types := [.sorcery] } [static (.additionalCost [.sacrifice 1 .creature]), spell (.gainLife .you 1)]] }, {}]
      [[.cast "Pay", .pick ["Kitten"]]] fun r => [("while choosing what to sacrifice", (r.views[0]?.map fun v => cardsSeen (v ()) .hand 0) == some [""]), ("afterwards", r.life 0 == 21 && r.seenBy 0 .hand 0 == ["Ox"])],
    k "a card that stops being revealed is a new object" [{ me with field := court :: wastes 2, hand := [look (.mayPlay (.top .you 1) { zone := .library } .endOfTurn), sorcery "Cover" 1 [spell (.toLibrary (.all .graveyard (.named "Kitten")) .top >> .mill .you 1)]], graveyard := [kitten] }, {}]
      [[.cast "Look", .resolve, .cast "Cover", .resolve, .cast "Ox"]] fun r => [("it can't be played until it's drawn next turn", r.game.turn == 7)],
    k "… as long as it's revealed, it's the same one" [{ me with field := court :: wastes 3, hand := [look (.mayPlay (.top .you 1) { zone := .library } .endOfTurn), sorcery "Wait" 1 [spell (.gainLife .you 1)]] }, {}]
      [[.cast "Look", .resolve, .cast "Wait", .resolve, .cast "Ox"]] fun r => [("cast at once", r.count .battlefield "Ox" == 1 && r.game.turn == 5)] ]

private def faceDown : List Test :=
  let morph : Card := cr "Shade" 1 5 5 [.keyword { kind := .morph, cost := [.mana [.generic 1]] }]
  let vault (who : Option Who) : Card := ench "Vault" [etb (.exileFaceDown (.top .you 1) who)]
  [ k "a face-down creature" [{ field := wastes 3, hand := [morph] }, {}] [[.cast "Shade" 1]] fun r =>
      [("you know what it is", (r.seenBy 0 .battlefield 0).contains "Shade"), ("the opponent sees a 2/2", let v := r.game.asSeenBy 1; v.battlefield.any fun o => (v.obj o).card.name == "" && (v.env.chars o).power == some 2)],
    k "a face-down creature that leaves is revealed" [{ field := wastes 4, hand := [morph, look (.toHand (.ref (.target 0))) [tgt .creature]] }, {}] [[.cast "Shade" 1, .resolve, .cast "Look"]] fun r => [("known in hand", r.seenBy 1 .hand 0 == ["Shade"])],
    k "whoever gains control of it may look" [{ field := wastes 4, hand := [morph, look (.modify (.ref (.target 0)) [.control .opponents] .forever) [tgt .creature]] }, {}] [[.cast "Shade" 1, .resolve, .cast "Look"]] fun r =>
      [("the new controller", (r.seenBy 1 .battlefield 0).contains "Shade")],
    k "a manifested card" [{ me with hand := [look (Act.manifestTop 1)] }, {}] [[.cast "Look"]] fun r => [("you", (r.seenBy 0 .battlefield 0).contains "Ox"), ("not the opponent", !(r.seenBy 1 .battlefield 0).contains "Ox")],
    k "exiled face down, and one player may look" [{ me with hand := [vault (some .you)] }, {}] [[.cast "Vault"]] fun r => [("you", r.seenBy 0 .exile 0 == ["Ox"]), ("not the opponent", r.seenBy 1 .exile 0 == [""])],
    k "exiled face down, and nobody may look" [{ me with hand := [vault none] }, {}] [[.cast "Vault"]] fun r => [("nobody", r.seenBy 0 .exile 0 == [""] && r.seenBy 1 .exile 0 == [""])],
    k "a card you looked at before it was exiled face down" [{ me with hand := [look (.lookAt (.top .you 1) >> .exileFaceDown (.ref .it) none)] }, {}] [[.cast "Look"]] fun r => [("you still know it", r.seenBy 0 .exile 0 == ["Ox"]), ("not the opponent", r.seenBy 1 .exile 0 == [""])],
    k "a foretold card" [{ field := wastes 2, hand := [sorcery "Omen" 1 [.keyword { kind := .foretell, cost := [.mana [.generic 1]] }, spell (.gainLife .you 1)]] }, {}] [[.aside "Omen"]] fun r => [("you", r.seenBy 0 .exile 0 == ["Omen"]), ("not the opponent", r.seenBy 1 .exile 0 == [""])],
    k "hideaway" [{ me with hand := [ench "Nook" [.keyword { kind := .hideaway, n := 3 }]] }, {}] [[.cast "Nook", .pick ["Elk"]]] fun r =>
      [("you know the exiled card", r.seenBy 0 .exile 0 == ["Elk"]), ("the opponent doesn't", r.seenBy 1 .exile 0 == [""]), ("nobody knows the bottom", (r.seenBy 0 .library 0).all (· == ""))] ]

/-- Questions that shouldn't come up. -/
private def needless : List Test :=
  [ k "nobody is asked about cipher when a spell without it resolves" [{ field := bear :: wastes 1, hand := [look (.gainLife .you 1)] }, {}] [[.cast "Look"]] fun r => [("no questions", r.asked == [] && r.life 0 == 21)],
    k "nor about casting a card that can't be cast" [{ field := wastes 1, hand := [look (.mustCast .it)] }, {}] [[.cast "Look"]] fun r => [("no questions", r.asked == [])] ]

private def moments : List Test :=
  let hand (r : Result) (i : Nat) (owner : PlayerId) : Option (List String) := r.views[i]?.map fun v => cardsSeen (v ()) .hand owner
  let bolt' : Card := sorcery "Marvel" 5 [.keyword { kind := .miracle, cost := [.mana [.generic 1]] }, spell (.gainLife .you 5)]
  let draw : Card := instant "Draw" 1 [spell (.draw .you 1)]
  [ k "you may look at a card before you reveal it for miracle" [{ field := wastes 2, hand := [draw], library := [bolt'] }, {}] [[.cast "Draw", .no]] fun r =>
      [("you see it when you're asked", hand r 0 0 == some ["Marvel"]), ("not revealed", r.seenBy 1 .hand 0 == [""])],
    k "… and then everyone knows it" [{ field := wastes 2, hand := [draw], library := [bolt'] }, {}] [[.cast "Draw", .yes]] fun r => [("revealed", r.seenBy 1 .hand 0 == ["Marvel"])],
    k "a player who controls another sees what they see" [{ field := wastes 1, hand := [look (.controlNextTurn .opponents)] }, { hand := [ox] }] [[.cast "Look", .wait .upkeep, .wait .main1]] fun r =>
      [("their hand", r.game.active == 1 && (r.seenBy 0 .hand 1).head? == some "Ox"), ("not the other way round", r.seenBy 1 .hand 0 == [])],
    { name := "… except cards outside the game", start := fun _ => (position [{ field := wastes 1, hand := [look (.controlNextTurn .opponents)] }, {}]).addOutside 1 ox, script := [[.cast "Look", .wait .upkeep, .wait .main1]]
      checks := fun r => [("their owner sees them", ((r.game.asSeenBy 1).player 1).outside.length == 1), ("their controller doesn't", ((r.game.asSeenBy 0).player 1).outside.isEmpty && r.game.active == 1)] },
    k "looking at a hand before naming a card" [{ field := wastes 1, hand := [card "Lens" [.generic 1] { types := [.artifact] } [static (.replacement (.asEnters .cardNameAfterLooking))]] }, { hand := [ox] }] [[.cast "Lens"]] fun r =>
      [("while naming it", hand r 0 1 == some ["Ox"])],
    k "a card revealed as a cost" [{ field := wastes 1, hand := [card "Kin" [.generic 1] { types := [.sorcery] } [.static (.additionalCost [.behold .creature]) .always [.stack, .hand], spell (.gainLife .you 1)], ox, elk] }, {}] [[.cast "Kin", .pick ["Elk"]]] fun r =>
      [("only that one", r.seenBy 1 .hand 0 == ["Elk", ""])],
    k "an ability of a card in hand reveals it" [{ field := wastes 1, hand := [cr "Seed" 3 3 3 [.activated { cost := [.mana [.generic 1]], body := Body.of (.gainLife .you 1), zone := .hand }]] }, {}] [[.use "Seed"]] fun r => [("Seed", r.seenBy 1 .hand 0 == ["Seed"] && r.life 0 == 21)] ]

def sightTests : List Test := zones ++ libraries ++ tops ++ faceDown ++ moments ++ needless

end MTG.Test
