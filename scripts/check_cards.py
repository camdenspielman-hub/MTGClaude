#!/usr/bin/env python3
"""Compare the ported cards of a set with an official card list.

usage: python3 -I scripts/check_cards.py path/to/FDN.json   (the MTGJSON file for the set)

The set code comes from the file.  Checks names, mana costs, colors, card types, subtypes, power, toughness, loyalty, keywords, and that
the numbers and costs written in each card's rules text also occur in its Lean definition or in the
helpers it uses.  The last check is a heuristic: it prints differences to look at, and exceptions that
have been looked at are listed below.
"""
import json, re, subprocess, sys
from pathlib import Path

root = Path(__file__).resolve().parent.parent
data = json.load(open(sys.argv[1]))["data"]
official = {}
for c in data["cards"]:
    # a reversible card is another printing with the same card on both sides
    if c["layout"] != "reversible_card": official.setdefault(c.get("faceName", c["name"]), c)

norm = lambda s: re.sub(r"[^a-z]", "", s.lower())
ours = {}
for line in subprocess.run([root / ".lake/build/bin/mtg", "cards", data["code"]], capture_output=True, text=True,
                           check=True).stdout.splitlines():
    n, name, cost, words, p, t, l, kinds, count, colors = line.split("\t")
    ours[name] = dict(n=n, cost=cost, words=sorted(norm(w) for w in words.split(",") if w), p=p, t=t,
                      l=l, kinds=sorted(norm(k) for k in kinds.split(",") if k), count=int(count),
                      colors=sorted(norm(c) for c in colors.split(",") if c))

problems = 0
def bad(name, what, a, b):
    global problems
    problems += 1
    print(f"{name}: {what}: official {a!r}, ours {b!r}")

for name in sorted(official.keys() - ours.keys()): bad(name, "missing", name, None)
for name in sorted(ours.keys() - official.keys()): bad(name, "unknown card", None, name)

COLOR = dict(W="white", U="blue", B="black", R="red", G="green")
# reprints are defined in the files of an earlier set
source = "\n".join(p.read_text() for p in sorted((root / "MTG/Cards").glob("*/*.lean")))
defs = {}
for m in re.finditer(r'^(?:defcard \d+|  (?:back|adventure|prepare|other)) "((?:[^"\\]|\\.)*)" (.*?)(?=^defcard|^  (?:back|adventure|prepare|other) "|^reprint|^/--|^def |^end )',
                     source, re.S | re.M):
    defs[m[1].replace('\\"', '"')] = m[2]

# What the definitions share: `def name … := …`.  Sets may use the same name for different things.
helpers = {}
for m in re.finditer(r'^(?:private )?(?:def|abbrev) (\S+)(.*?)(?=^(?:private )?(?:def|abbrev) |^defcard|^reprint|^/-|^end |^section|^namespace|^open )',
                     source + "\n" + (root / "MTG/Cards/Prelude.lean").read_text(), re.S | re.M):
    helpers[m[1]] = helpers.get(m[1], "") + m[2]

def expand(text, depth=3):
    """The definition with the text of the helpers it uses behind it."""
    seen, new = set(), {w for w in re.findall(r"[A-Za-z][\w']*", text)}
    for _ in range(depth):
        new = {w for w in new if w in helpers} - seen
        seen |= new
        new = {w for h in new for w in re.findall(r"[A-Za-z][\w']*", helpers[h])}
    return " ".join([text] + [helpers[h] for h in sorted(seen)])

WORDS = dict(two=2, three=3, four=4, five=5, six=6, seven=7, eight=8, nine=9, ten=10, thirteen=13)
def text_numbers(text):
    text = re.sub(r"\([^)]*\)", "", text)                     # reminder text
    text = re.sub(r"\{[^}]*\}", "", text)                     # costs are compared separately
    text = re.sub(r"^• [A-Z][^—.]* — ", "", text, flags=re.M)  # names of modes
    text = re.sub(r"[+\-−]?\d+/[+\-−]?\d+ [^.]*?token", "token", text)  # tokens have their own table
    text = text.replace("+1/+1 counter", "counter").replace("−", "-")
    ns = [int(x) for x in re.findall(r"\d+", text)]
    ns += [WORDS[w] for w in re.findall(r"[a-z]+", text.lower()) if w in WORDS]
    return {n for n in ns if n > 1}

# Keyword actions aren't keyword abilities (701).
skipped = {"equip", "enchant", "scry", "surveil", "mill", "fight", "blight", "investigate", "recruit",
           "empowerjace", "discover"}
# Keyword abilities that are written with a dash, like the ability words and flavor words that have no
# rules meaning (207.2c), and what they are called in the definitions.
DASHED = {"boast": "boast", "exhaust": "exhaust", "powerup": "powerUp"}
EXPECTED = {
    # "one, two, or three targets" is written as a range from 1 to 3
    ("Biogenic Upgrade", 2), ("Gandalf, Spark Starter", 2),
    # two targets, or two choices, one after the other
    ("Kitsune, Dragon's Daughter", 2), ("Michelangelo's Technique", 2)}
symbols = lambda cost: sorted(re.findall(r"\{[^}]*\}", cost))
for name in sorted(official.keys() & ours.keys()):
    a, b = official[name], ours[name]
    words = sorted(norm(w) for w in a.get("supertypes", []) + a["types"] + a.get("subtypes", []))
    if words != b["words"]: bad(name, "types", words, b["words"])
    if a.get("manaCost") is None:
        if b["cost"] != "none": bad(name, "mana cost", None, b["cost"])
    elif symbols(a["manaCost"]) != symbols(re.match(r'"([^"]*)"', defs.get(name, '""'))[1]):
        bad(name, "mana cost", a["manaCost"], b["cost"])
    if sorted(COLOR[c] for c in a["colors"]) != b["colors"]: bad(name, "colors", a["colors"], b["colors"])
    # without the cost, the type line and the printed numbers
    mine = expand(re.sub(r'^"[^"]*" "[^"]*"( -?\d+/\d+)?( loyalty \d+)?', "", defs.get(name, "")))
    vessel = "Spacecraft" in a.get("subtypes", []) and "power" in a
    if vessel and not re.search(rf"\b{a['power']},? {a['toughness']}\b", defs.get(name, "")):
        bad(name, "power and toughness", (a["power"], a["toughness"]), None)
    for key, stat in (("power", "p"), ("toughness", "t"), ("loyalty", "l")):
        x = str(a.get(key, "")).replace("+*", "").replace("*", "0")
        # a Spacecraft only has them in its last striation (721.2b)
        if x != b[stat] and not (vessel and key != "loyalty"): bad(name, key, x, b[stat])
    text = a.get("text", "")
    # keyword abilities printed on lines of their own
    kws = []
    # typecycling is cycling with a filter (702.29e)
    plain_kind = lambda k: "cycling" if k.endswith("cycling") else k
    plain = re.sub(r"\([^)]*\)", "", text)
    named = {norm(k) for k in a.get("keywords", []) if not re.search(rf"^(• |[^\n]*\| )?{re.escape(k)} — ", plain, re.M | re.I)}
    for k in {norm(k) for k in a.get("keywords", [])} & DASHED.keys():
        if DASHED[k] not in mine: bad(name, "keywords", k, None)
    for para in plain.split("\n"):
        parts = [norm(re.split(r" from |—| \{| for | \d|^enchant ", part.strip())[0]) for part in re.split(r", (?!where)", para)]
        # "…have trample, haste" isn't a line of keywords
        if parts[0] in named: kws += [plain_kind(k) for k in parts if k in named]
    if sorted(k for k in kws if k not in skipped) != sorted(k for k in b["kinds"] if k not in skipped):
        bad(name, "keywords", sorted(kws), b["kinds"])
    reductions = {int(x) for x in re.findall(r"costs? \{(\d+)\} less", text)} - {1}
    have = {int(x) for x in re.findall(r"\d+", mine)}
    missing = {n for n in (text_numbers(text) | reductions) - have if (name, n) not in EXPECTED}
    if missing: bad(name, "numbers in text but not in definition", sorted(missing), None)
    # mana symbols that appear in the text must appear in the definition
    costs = {x for x in re.findall(r"(?:\{[^}]*\})+", re.sub(r"\([^)]*\)", "", text))} 
    for c in costs:
        # "a spell with {X} in its mana cost", "an amount of {C}", and costs that are computed
        if re.search(r"(spell|card) with \{X\}|amount of ", text) and c in ("{X}", "{C}"): continue
        n = re.match(r"\{(\d+)\}", c)
        if n and int(n[1]) in have and c[n.end():] in mine: continue
        # a cost that a helper puts together from colors
        if n and int(n[1]) in have and all("." + COLOR.get(x, "?") in mine for x in re.findall(r"\{(.)\}", c[n.end():].replace("{T}", ""))): continue
        c2 = re.sub(r"\{T\}", "", c)
        # "if {W}{W} was spent to cast it"
        spent = re.fullmatch(r"\{([WUBRG])\}\{\1\}", c)
        if spent and f"if {c} was spent" in text and f"etbPaidWith .{COLOR[spent[1]]}" in mine: continue
        if c2 and c2 not in mine and not re.search(r"Add " + re.escape(c), text) \
                and not re.search(r"(or|add|Add X|or X) " + re.escape(c), text) \
                and not re.search(r"costs? " + re.escape(c) + " less", text): bad(name, "cost not in definition", c2, None)

print(f"{len(ours)} cards compared, {problems} differences")
sys.exit(1 if problems else 0)
