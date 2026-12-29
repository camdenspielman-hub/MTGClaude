# Magic: The Gathering in Lean

The Comprehensive Rules (effective November 6, 2026) as a Lean 4 program that plays the game and
that theorems can be proved about, with every card of eight sets ported to it, 2,275 different cards in all:

| Set | Cards | New |
|---|--:|--:|
| Foundations (`FDN`) | 517 | 517 |
| Lorwyn Eclipsed (`ECL`) | 273 | 266 |
| Teenage Mutant Ninja Turtles (`TMT`) | 195 | 188 |
| Secrets of Strixhaven (`SOS`) | 271 | 263 |
| Marvel Super Heroes (`MSH`) | 281 | 275 |
| The Hobbit (`HOB`) | 193 | 188 |
| Reality Fracture (`FRA`) | 285 | 277 |
| Star Trek (`TRK`) | 311 | 301 |

The other cards are also in a set further up.

- **Rules.** About 15,500 lines of Lean, no dependencies. Each definition cites the rules it
  implements, as in `@[cr "704.5a"]`. Of the 2,250 rules that say something to compute and are in
  scope, 2,246 are implemented and 4 are simplified. Those numbers are the author's
  claims, not proofs; [COVERAGE.md](COVERAGE.md) lists the decision for each rule that isn't
  implemented.
- **Cards.** Each card is data, written close to its printed text. All have been compared with
  the official text, and each is used in at least one scenario.
- **Theorems.** 65, about the same definitions the engine runs.

## Try it

Install [elan](https://github.com/leanprover/elan), which fetches the right version of Lean. Then:

```bash
lake build
```

```bash
.lake/build/bin/mtg watch 3
```

That plays a game between two random players with random decks of the ported cards. The number is the seed.

```bash
lake test
```

That runs 5,532 scenarios, plays every card once, and plays ten random games, in about a minute on four cores.
After every step of a card test or random game it checks properties such as "no object is in two
zones" and "nobody gets priority while a state-based action is waiting". The random players see only what
the rules let them see, and all tests check that nobody is offered a card that's hidden from them.

## What a card looks like

```lean
defcard 15 "Hare Apparent" "{1}{W}" "Creature — Rabbit Noble" 2/2 [
  etb (make (countField (.mine &&& .other &&& .named "Hare Apparent")) rabbit11),
  static .anyNumberInDeck]
```

`etb` is "when this enters", `make` creates tokens, and `countField` counts permanents.
The words cards are written with are in `MTG/Cards/Prelude.lean`; the language underneath, with its
effects, costs, triggers, filters and static abilities, is in `MTG/Syntax.lean`.

The rules say how the game works, but not every phrase a card can use, so a new set can need new words in
that language. About 30 of the 273 cards in Lorwyn Eclipsed did, and 221 of the 1,492 new cards in the six sets
after it.

A test sets up a position, says what each player does, and checks the result:

```lean
t "block and trade" [{ field := [c "Bear Cub"] }, { field := [c "Swab Goblin"] }]
  [[.attack ["Bear Cub"], .wait .endCombat], [.block [("Swab Goblin", "Bear Cub")]]]
  fun r => [("bear died", r.count .graveyard "Bear Cub" == 1),
    ("goblin died", r.count .graveyard "Swab Goblin" == 1), ("life", r.life 1 == 20)]
```

## How it works

A game is a value of type `Game`. `Game.tick` advances it by one small step. When a player has to
decide something, or something is random, the step stops at a `Query` whose answer type contains only
legal answers. A step is therefore a tree of questions, and the engine never picks an answer itself.
An `Agent` does. Theorems speak about all answers at once.

Hands, libraries and face-down cards are hidden. `Game.asSeenBy` is the position as one player sees it:
cards they don't know are blank, and nothing tells which of them is which. A player is a `Strategy`, a
function from that view and a question to an answer, and `table` lets several of them play each other, as in
`mtg watch`. The scripts in the tests do see everything.

| File in `MTG/` | Contents |
|---|---|
| `Basic`, `Subtypes`, `KeywordKind` | colors, mana, types, the list of keywords |
| `Syntax` | the language of cards |
| `Decision` | questions, answers, agents |
| `State` | objects, players, the game |
| `Eval`, `Layers` | what filters and amounts mean; continuous effects in their layers (613) |
| `Keywords`, `Actions` | keyword abilities (702) and keyword actions (701) written out as abilities and effects |
| `Events` | zone changes, replacement effects (614–616), triggers (603) |
| `Cast`, `Resolve` | casting, activating, targets, costs, mana; carrying out effects |
| `Combat`, `Turn` | combat (506–511), the turn, priority, state-based actions (704), restarting the game (728) |
| `Loop` | loops (104.4b, 733) |
| `Session` | subgames: a game together with the games it interrupts (730) |
| `Text`, `TextChange`, `Equal` | effects that change words in a card's text (612); comparing abilities |
| `Commander` | partner commanders and color identity (903) |
| `Dungeons` | the dungeons (309) |
| `Agent` | the scripted and the random player |
| `Sight` | hidden information: what each player can see, and players who see only that |
| `Theorems` | what's proved |
| `Cards/` | a folder for each set, and in `Special` a few old cards whose rules need them, such as Shahrazad |
| `Test/` | scenarios, random games, the test driver |

## What is proved

The theorems in `MTG/Theorems.lean` rest only on Lean's standard axioms. Among them:

- The game never gets stuck: every step can be completed with legal answers (`Game.tick_total`).
- An illegal action is undone completely (`M.attempt_rewinds`).
- Once a game has a result, nothing changes it (`Game.outcome_never_changes`).
- A card that changes zones becomes a new object without its counters or damage
  (`Game.move_new_object`, `Game.move_no_memory`).
- Players at 0 life or with ten poison counters lose, unless something says they can't
  (`zero_life_loses`, `ten_poison_loses`, `cant_lose`).
- Every target offered to a player is legal (`offered_targets_legal`).
- What a player sees depends neither on which card lies behind an object they can't see nor on the order of
  cards they can't tell apart (`Game.asSeenBy_card`, `Game.asSeenBy_order`).

There is no proof that the engine as a whole matches the English text. The evidence for that is the
citations and the scenarios.

## What it doesn't do

[COVERAGE.md](COVERAGE.md) lists the four rules that are simplified. The limits most likely to
matter:

- **A view can know less than a perfect memory.** What a player sees contains every card they know for
  certain. When only something vaguer is known, such as "one of these two cards went back to the hand", it
  shows nothing. When a card has to be named, the names on offer are those of the cards in the game, unless
  the game is given a list in `Game.oracle`.
- **Loops are recognized by their pattern.** No program can tell for every position whether the mandatory
  actions in it ever end, because Magic can simulate any computer. The game is a draw (104.4b) when the same
  things keep happening and every number that changes keeps growing, past any number written on a card.
  Whatever that misses is a draw after 10,000 steps in which nobody chose anything (`Format.patience`).
- **Multiplayer** covers free-for-all and the main rules of Commander. The other variants of sections
  8 and 9 are out of scope, and so are deck construction and tournament rules.

Two cards differ from their text in play: Sorcerous Spyglass and Petrified Hamlet can name only cards that
are in the game being played, unless the game is given a longer list in `Game.oracle`. Every ported card
is used in at least one scenario, but a scenario doesn't always try everything its card can do.

130 of the 195 keyword abilities are on none of these cards. They're tested with made-up cards, usually in one
simple situation, so expect to find more mistakes there, above all where two of them meet. Each new set has
turned up mistakes of that kind. In the last six sets many of them came to light through official rulings about
unusual situations, such as a spell with buyback that loses its only target.

## Checking it

`scripts/coverage.py` compares the citations in the code with the list of rule numbers, applies the
decisions in `coverage/review.tsv`, and writes `COVERAGE.md` and `coverage/index.tsv`. With `--check`
it only reports problems, such as a citation of a rule that doesn't exist.

`scripts/check_cards.py` compares costs, types, power, toughness, keywords and numbers of a set's cards
with its card list in MTGJSON format, which isn't included.

`scripts/textchange.py` writes `MTG/TextChange.lean`, the functions that visit every word in a card's
text. Run it after changing a type in `MTG/Syntax.lean`; `--check` reports whether the file is current.

A citation is a claim by the author that a definition implements a rule, not a proof, so it can be wrong.

---

Unofficial fan content, not approved or endorsed by Wizards of the Coast. Magic: The Gathering and
the names of its cards belong to Wizards of the Coast. The rules text isn't reproduced here; the
[official document](https://magic.wizards.com/en/rules) has it.
