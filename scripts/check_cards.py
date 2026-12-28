#!/usr/bin/env python3
"""Compare the ported cards of a set with an official card list.

usage: python3 -I scripts/check_cards.py path/to/FDN.json   (the MTGJSON file for the set)

The set code comes from the file.  Checks names, mana value, colors, card types, subtypes, power, toughness, loyalty, keywords, and that
the numbers written in each card's rules text also occur in its Lean definition.  The last check is
a heuristic: it prints differences to look at, and exceptions that have been looked at are listed
below.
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
for m in re.finditer(r'^(?:defcard \d+|  (?:back|adventure|prepare|other)) "([^"]*)" (.*?)(?=^defcard|^  (?:back|adventure|prepare|other) "|^reprint|^/--|^def |^end )',
                     source, re.S | re.M):
    defs[m[1]] = m[2]

WORDS = dict(two=2, three=3, four=4, five=5, six=6, seven=7, eight=8, nine=9, ten=10, thirteen=13)
def text_numbers(text):
    text = re.sub(r"\([^)]*\)", "", text)                     # reminder text
    text = re.sub(r"\{[^}]*\}", "", text)                     # costs are compared separately
    text = re.sub(r"[+\-−]?\d+/[+\-−]?\d+ [^.]*?token", "token", text)  # tokens have their own table
    text = text.replace("+1/+1 counter", "counter").replace("−", "-")
    ns = [int(x) for x in re.findall(r"\d+", text)]
    ns += [WORDS[w] for w in re.findall(r"[a-z]+", text.lower()) if w in WORDS]
    return {n for n in ns if n > 1}

# Ability words have no rules meaning (207.2c), and keyword actions aren't keyword abilities (701).
skipped = {"equip", "enchant", "landfall", "raid", "threshold", "morbid", "ferocious", "formidable",
           "alliance", "scry", "surveil", "mill", "fight", "vivid", "blight"}
# Shorthand that stands for a number.
SHORT = {"threshold": 7, "bigCreature": 4, "castsBig": 4, "eclipsed": 4, "shockland": 2}
# "one, two, or three target creatures" is written as a range from 1 to 3.
EXPECTED = {("Biogenic Upgrade", 2)}
for name in sorted(official.keys() & ours.keys()):
    a, b = official[name], ours[name]
    words = sorted(norm(w) for w in a.get("supertypes", []) + a["types"] + a.get("subtypes", []))
    if words != b["words"]: bad(name, "types", words, b["words"])
    if a.get("manaCost") is None:
        if b["cost"] != "none": bad(name, "mana cost", None, b["cost"])
    elif float(b["cost"].split()[0]) != a["manaValue"]:
        bad(name, "mana value", a["manaValue"], b["cost"])
    if sorted(COLOR[c] for c in a["colors"]) != b["colors"]: bad(name, "colors", a["colors"], b["colors"])
    for key, mine in (("power", "p"), ("toughness", "t"), ("loyalty", "l")):
        x = str(a.get(key, ""))
        if (x.replace("*", "0") or "") != b[mine]: bad(name, key, x, b[mine])
    text = a.get("text", "")
    # keyword abilities printed on lines of their own
    kws = []
    # typecycling is cycling with a filter (702.29e)
    plain_kind = lambda k: "cycling" if k.endswith("cycling") else k
    plain = re.sub(r"\([^)]*\)", "", text)
    for para in plain.split("\n"):
        for part in re.split(r", (?!where)", para):
            k = norm(re.split(r" from |—| \{| for | \d|^enchant ", part.strip())[0])
            if k in {norm(x) for x in a.get("keywords", [])}: kws.append(plain_kind(k))
    if sorted(k for k in kws if k not in skipped) != sorted(k for k in b["kinds"] if k not in skipped):
        bad(name, "keywords", sorted(kws), b["kinds"])
    mine = defs.get(name, "")
    reductions = {int(x) for x in re.findall(r"costs? \{(\d+)\} less", text)} - {1}
    have = {int(x) for x in re.findall(r"\d+", mine)} | {n for w, n in SHORT.items() if w in mine}
    missing = {n for n in (text_numbers(text) | reductions) - have if (name, n) not in EXPECTED}
    if missing: bad(name, "numbers in text but not in definition", sorted(missing), None)
    # mana symbols that appear in the text must appear in the definition
    costs = {x for x in re.findall(r"(?:\{[^}]*\})+", re.sub(r"\([^)]*\)", "", text))} 
    for c in costs:
        c2 = re.sub(r"\{T\}", "", c)
        # "if {W}{W} was spent to cast it"
        spent = re.fullmatch(r"\{([WUBRG])\}\{\1\}", c)
        if spent and f"if {c} was spent" in text and f"etbPaidWith .{COLOR[spent[1]]}" in mine: continue
        if c2 and c2 not in mine and not re.search(r"Add " + re.escape(c), text) \
                and not re.search(r"(or|add|Add X|or X) " + re.escape(c), text) \
                and not re.search(r"costs? " + re.escape(c) + " less", text): bad(name, "cost not in definition", c2, None)

print(f"{len(ours)} cards compared, {problems} differences")
sys.exit(1 if problems else 0)
