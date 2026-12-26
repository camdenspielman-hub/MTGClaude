# Magic: The Gathering in Lean

The Comprehensive Rules (effective November 6, 2026) as a Lean 4 program that plays the game and
that theorems can be proved about, with all 517 differently named cards of Foundations ported to it.

- **Rules.** About 13,000 lines of Lean, no dependencies. Each definition cites the rules it
  implements, as in `@[cr "704.5a"]`. Of the 2,235 rules that say something to compute and are in
  scope, 2,228 are implemented and 7 are simplified. Those numbers are the author's
  claims, not proofs; [COVERAGE.md](COVERAGE.md) lists the decision for each rule that isn't
  implemented.
- **Cards.** Each card is data, written close to its printed text. All 517 have been compared with
  the official text, and each is played once by the tests.
- **Theorems.** 56, about the same definitions the engine runs.

## Try it

Install [elan](https://github.com/leanprover/elan), which fetches the right version of Lean. Then:

```bash
lake build
```

```bash
.lake/build/bin/mtg watch 3
```

That plays a game between two random players with random Foundations decks. The number is the seed.

```bash
lake test
```

That runs 1,322 scenarios, plays every card once, and plays ten random games, in about 40 seconds.
After every step of a card test or random game it checks properties such as "no object is in two
zones" and "nobody gets priority while a state-based action is waiting".

## What a card looks like

```lean
defcard 15 "Hare Apparent" "{1}{W}" "Creature — Rabbit Noble" 2/2 [
  etb (make (countField (.mine &&& .other &&& .named "Hare Apparent")) rabbit11),
  static .anyNumberInDeck]
```

`etb` is "when this enters", `make` creates tokens, and `countField` counts permanents.
The words cards are written with are in `MTG/Cards/Prelude.lean`; the language underneath, with its
effects, costs, triggers, filters and static abilities, is in `MTG/Syntax.lean`.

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
An `Agent` does: a script in the tests, a random player in `mtg watch`. Theorems speak about all
answers at once.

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
| `Theorems` | what's proved |
| `Cards/` | Foundations, and in `Special` a few old cards whose rules need them, such as Shahrazad |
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

There is no proof that the engine as a whole matches the English text. The evidence for that is the
citations and the scenarios.

## What it doesn't do

[COVERAGE.md](COVERAGE.md) lists the seven rules that are simplified. The limits most likely to
matter:

- **Nothing is hidden.** An agent sees the whole position, including hands, libraries and face-down
  cards. Two players who shouldn't know everything need a layer that filters it.
- **Loops are recognized by their pattern.** No program can tell for every position whether the mandatory
  actions in it ever end, because Magic can simulate any computer. The game is a draw (104.4b) when the same
  things keep happening and every number that changes keeps growing, past any number written on a card.
  Whatever that misses is a draw after 10,000 steps in which nobody chose anything (`Format.patience`).
- **Multiplayer** covers free-for-all and the main rules of Commander. The other variants of sections
  8 and 9 are out of scope, and so are deck construction and tournament rules.

One Foundations card differs from its text in play: Sorcerous Spyglass can name only cards that are in
the game being played, unless the game is given a longer list in `Game.oracle`. Every one of the 517
cards is used in at least one scenario, but a scenario doesn't always try everything its card can do.

Most keywords and many effects aren't in Foundations. They're tested with made-up cards, usually in one
simple situation, so expect to find more mistakes there than in Foundations, above all where two of
them meet.

## Checking it

`scripts/coverage.py` compares the citations in the code with the list of rule numbers, applies the
decisions in `coverage/review.tsv`, and writes `COVERAGE.md` and `coverage/index.tsv`. With `--check`
it only reports problems, such as a citation of a rule that doesn't exist.

`scripts/check_cards.py` compares costs, types, power, toughness, keywords and numbers of the ported
cards with a card list in MTGJSON format, which isn't included.

`scripts/textchange.py` writes `MTG/TextChange.lean`, the functions that visit every word in a card's
text. Run it after changing a type in `MTG/Syntax.lean`; `--check` reports whether the file is current.

A citation is a claim by the author that a definition implements a rule, not a proof, so it can be wrong.

---

Unofficial fan content, not approved or endorsed by Wizards of the Coast. Magic: The Gathering and
the names of its cards belong to Wizards of the Coast. The rules text isn't reproduced here; the
[official document](https://magic.wizards.com/en/rules) has it.
