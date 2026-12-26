#!/usr/bin/env python3
"""Generate MTG/Subtypes.lean from rule 205.3 of the Comprehensive Rules text.

usage: gen_subtypes.py path/to/MagicCompRules.txt > MTG/Subtypes.lean
"""
import re, sys

text = open(sys.argv[1], encoding="utf-8-sig").read().replace("\r", "\n")

def rule(num):
    return re.search(r"^" + re.escape(num) + r" (.*)$", text, re.M).group(1)

def names(num, start):
    body = rule(num)
    body = body[body.index(start) + len(start):]
    body = re.sub(r"\s*\(see rule [0-9.a-z]+\)", "", body)
    # the list is one sentence; stop at its full stop
    body = re.split(r"\.(?:\s|$)", body)[0]
    parts = [re.sub(r"^and ", "", p.strip()) for p in body.split(",")]
    return [p for p in parts if p]

def ident(n):
    words = re.split(r"[ \-]", n.replace("’", "'").replace("'", ""))
    s = "".join(w[0].upper() + w[1:] for w in words)
    return s[0].lower() + s[1:]

LISTS = [
    ("ArtifactType", "205.3g", "The artifact types are "),
    ("EnchantmentType", "205.3h", "The enchantment types are "),
    ("LandType", "205.3i", "The land types are "),
    ("PlaneswalkerType", "205.3j", "The planeswalker types are "),
    ("SpellType", "205.3k", "The spell types are "),
    ("CreatureType", "205.3m", "All other creature types are one word long: "),
]

print("import MTG.Rules\n")
print("/-!\nGenerated from rule 205.3 by `scripts/gen_subtypes.py`. Do not edit by hand.\n-/\n")
print("namespace MTG\n")
for ty, num, start in LISTS:
    ns = names(num, start)
    if ty == "CreatureType":
        ns = sorted(ns + ["Time Lord"])
    assert len(ns) == len(set(ns)), ty
    print(f"/-- Rule {num}. -/\n@[cr \"{num}\"]\ninductive {ty} where")
    line = "  "
    for n in ns:
        item = f"| «{ident(n)}» "
        if len(line) + len(item) > 98:
            print(line.rstrip()); line = "  "
        line += item
    print(line.rstrip())
    print("  deriving DecidableEq, Repr, Inhabited, Ord, Lean.ToExpr\n")
    print(f"/-- Every {ty} with its printed name. -/\ndef {ty}.table : List (String × {ty}) := [")
    line = "  "
    for i, n in enumerate(ns):
        item = f'("{n.replace(chr(8217), chr(39))}", .«{ident(n)}»)' + ("" if i == len(ns) - 1 else ", ")
        if len(line) + len(item) > 98:
            print(line.rstrip()); line = "  "
        line += item
    print(line.rstrip() + "]\n")
print("end MTG")
