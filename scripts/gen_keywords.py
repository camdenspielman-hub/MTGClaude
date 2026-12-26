#!/usr/bin/env python3
"""Generate MTG/KeywordKind.lean from the headings of rule 702.

usage: gen_keywords.py path/to/MagicCompRules.txt > MTG/KeywordKind.lean
"""
import re, sys

text = open(sys.argv[1], encoding="utf-8-sig").read().replace("\r", "\n")
seen = {}
for num, name in re.findall(r"^702\.(\d+)\. (.{1,60})$", text, re.M):
    if num != "1":
        seen[int(num)] = name.strip().replace("’", "'")

def ident(n):
    if "Infinity" in n:
        return "infinity"
    n = re.sub(r"[^A-Za-z \-]", "", n)
    words = [w for w in re.split(r"[ \-]", n) if w]
    s = "".join(w[0].upper() + w[1:] for w in words)
    return s[0].lower() + s[1:]

print("import MTG.Rules\n")
print("/-!\nGenerated from the headings of rule 702 by `scripts/gen_keywords.py`. Do not edit by hand.\n-/\n")
print("namespace MTG\n")
print("/-- The keyword abilities, in the order of rule 702. -/\n@[cr \"702.1\"]\ninductive KeywordKind where")
line = "  "
for k in sorted(seen):
    item = f"| «{ident(seen[k])}» "
    if len(line) + len(item) > 98:
        print(line.rstrip()); line = "  "
    line += item
print(line.rstrip())
print("  deriving DecidableEq, Repr, Inhabited, Ord\n")
print("/-- Every keyword ability with its printed name and the number `n` of its rule 702.n. -/")
print("def KeywordKind.table : List (String × Nat × KeywordKind) := [")
rows = [f'  ("{seen[k]}", {k}, .«{ident(seen[k])}»)' for k in sorted(seen)]
print(",\n".join(rows) + "]\n")
print("end MTG")
