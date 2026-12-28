#!/usr/bin/env python3
"""Generate MTG/TextChange.lean: a walk over all the text of a card.

Card text is data (MTG/Syntax.lean), so an effect that changes words in it has to visit every
constructor.  This script reads the inductive types in Basic.lean and Syntax.lean and writes one
function per type, `X.walk`, that rebuilds a value while handing every color word, subtype, mana
symbol, kind of mana, number, statistic and token to a hook.

    python3 scripts/textchange.py            write the file
    python3 scripts/textchange.py --check    fail if the file is out of date
"""
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
OUT = ROOT / "MTG" / "TextChange.lean"

# the types whose values are handed to a hook, and the hook
HOOKS = {
    "Color": "color",
    "Subtype": "subtype",
    "CreatureType": "creature",
    "LandType": "land",
    "ManaSymbol": "symbol",
    "ManaType": "mana",
    "Nat": "number",
    "Int": "integer",
    "TurnStat": "stat",
}
ALIASES = {"ManaCost": "List ManaSymbol", "PlayerId": "Nat", "ObjId": "Nat"}


def strip_comments(text):
    out, i, depth = [], 0, 0
    while i < len(text):
        if text.startswith("/-", i):
            depth += 1
            i += 2
        elif text.startswith("-/", i) and depth:
            depth -= 1
            i += 2
        elif depth:
            i += 1
        elif text.startswith("--", i):
            i = text.index("\n", i)
        else:
            out.append(text[i])
            i += 1
    return "".join(out)


def split_top(text, sep):
    """Split at `sep` outside of all brackets."""
    parts, depth, last = [], 0, 0
    for i, c in enumerate(text):
        if c in "([{⟨":
            depth += 1
        elif c in ")]}⟩":
            depth -= 1
        elif c == sep and depth == 0:
            parts.append(text[last:i])
            last = i + 1
    parts.append(text[last:])
    return parts


def drop_default(text):
    i = text.find(":=")
    return (text if i < 0 else text[:i]).strip()


def binders(text):
    """`(a b : T := d) (c : U)` as a list of (name, type)."""
    result, i = [], 0
    while i < len(text):
        if text[i] != "(":
            i += 1
            continue
        depth, j = 0, i
        while True:
            depth += {"(": 1, ")": -1}.get(text[j], 0)
            j += 1
            if depth == 0:
                break
        names, ty = text[i + 1 : j - 1].split(":", 1)
        result += [(n, drop_default(ty)) for n in names.split()]
        i = j
    return result


def parse(text):
    """All inductive types and structures, in order: name -> (kind, [(constructor, fields)], block)."""
    types, block = {}, 0
    text = re.sub(r"@\[[^\]]*\]", "", strip_comments(text))
    starts = [m for m in re.finditer(r"^(mutual|end|inductive|structure|def|abbrev|deriving|attribute|private|namespace|instance|theorem)\b.*", text, re.M)]
    depth = 0
    for m, nxt in zip(starts, starts[1:] + [None]):
        word = m.group(1)
        if word == "mutual":
            block += 1
            depth = block
        elif word == "end":
            depth = 0
        elif word in ("inductive", "structure"):
            body = text[m.start() : nxt.start() if nxt else len(text)]
            name = body.split()[1]
            body = body[body.index("where") + 5 :]
            body = re.split(r"^\s*deriving\b", body, flags=re.M)[0]
            if word == "structure":
                fields = [f for f in re.findall(r"^  (\w+) : (.*)$", body, re.M)]
                types[name] = ("structure", [("mk", [(n, drop_default(t)) for n, t in fields])], depth)
            else:
                cons = []
                for part in split_top(body, "|")[1:]:
                    part = part.strip()
                    c = re.match(r"[\w«»']+", part).group(0)
                    cons.append((c, binders(part[len(c) :])))
                types[name] = ("inductive", cons, depth)
    return types


def tokens(ty):
    return re.findall(r"[A-Za-z]+", ty)


def interesting(types):
    """The types that contain something for a hook."""
    found = set(HOOKS)
    while True:
        more = {
            n
            for n, (_, cons, _) in types.items()
            if n not in found and any(t in found for _, fs in cons for _, ty in fs for t in tokens(expand(ty)))
        }
        if not more:
            return found
        found |= more


def expand(ty):
    for a, b in ALIASES.items():
        ty = re.sub(rf"\b{a}\b", f"({b})", ty)
    return ty


def unparen(ty):
    ty = ty.strip()
    while ty.startswith("("):
        depth = 0
        for i, c in enumerate(ty):
            depth += {"(": 1, ")": -1}.get(c, 0)
            if depth == 0:
                break
        if i != len(ty) - 1:
            break
        ty = ty[1:-1].strip()
    return ty


def walker(ty, found, level=0):
    """A function of type `ty → m ty`, or None if nothing in it can change."""
    ty = unparen(expand(ty))
    if not any(t in found for t in tokens(ty)):
        return None
    parts = split_top(ty, "×")
    if len(parts) > 1:
        names = [f"y{level}_{i}" for i in range(len(parts))]
        fs = [walker(p, found, level + 1) for p in parts]
        done = [f"(← ({f}) {n})" if f else n for f, n in zip(fs, names)]
        return f"fun ({', '.join(names)}) => do return ({', '.join(done)})"
    head, _, rest = ty.partition(" ")
    if head in ("List", "Option"):
        inner = walker(rest, found, level + 1)
        return f"fun z{level} => z{level}.mapM ({inner})"
    if ty in HOOKS:
        return f"h.{HOOKS[ty]}"
    if ty == "Face":
        return "fun f => do h.token f (← Face.walk h n f)"
    return f"{ty}.walk h n"


def generate():
    basic = parse((ROOT / "MTG" / "Basic.lean").read_text())
    syntax = parse((ROOT / "MTG" / "Syntax.lean").read_text())
    types = {**{k: v for k, v in basic.items() if k == "TypeLine"}, **syntax}
    types.pop("Card", None)
    found = interesting(types)
    out = [HEADER]
    done_blocks = set()

    def define(name):
        kind, cons, _ = types[name]
        lines = [f"def {name}.walk (h : Words m) : Nat → {name} → m {name}", "  | 0, same => pure same"]
        plain = 0
        for c, fields in cons:
            fs = [walker(ty, found) for _, ty in fields]
            if not any(fs):
                plain += 1
                continue
            vs = [f"a{i}" for i in range(len(fields))]
            pat = f"⟨{', '.join(vs)}⟩" if kind == "structure" else f".{c} {' '.join(vs)}"
            args = [f"(← ({f}) {v})" if f else v for f, v in zip(fs, vs)]
            # the events that an amount looks back at are handed over as a whole
            if c == "happened":
                args = [f"(← h.past {a})" for a in args]
            build = f"{name}.{c} {' '.join(args)}"
            lines += [f"  | n + 1, {pat} => do", f"    return {build}"]
        if plain:
            lines.append("  | _, same => pure same")
        return "\n".join(lines)

    for name, (_, _, block) in types.items():
        if name not in found or name in HOOKS:
            continue
        if block:
            if block in done_blocks:
                continue
            done_blocks.add(block)
            group = [n for n, t in types.items() if t[2] == block and n in found and n not in HOOKS]
            out.append("mutual\n\n" + "\n\n".join(map(define, group)) + "\n\nend\n")
        else:
            out.append(define(name) + "\n")
    out.append("end\n\nend MTG\n")
    return "\n".join(out)


HEADER = """import MTG.Syntax

/-!
# Walking over text

Generated by `scripts/textchange.py` from the types in `MTG/Syntax.lean`.  Don't edit it by hand.

`X.walk h n x` rebuilds `x` and hands every color word, subtype, mana symbol, kind of mana and token in it
to the hooks `h`.  Text nested deeper than `n` levels stays as it is; `Reword.depth` is far more than any
card needs.
-/

namespace MTG

/-- What to do with the words of a text. -/
structure Words (m : Type → Type) where
  color : Color → m Color
  subtype : Subtype → m Subtype
  creature : CreatureType → m CreatureType
  land : LandType → m LandType
  symbol : ManaSymbol → m ManaSymbol
  mana : ManaType → m ManaType
  number : Nat → m Nat
  integer : Int → m Int
  /-- something that is counted during a turn -/
  stat : TurnStat → m TurnStat
  /-- an event of the turn that is counted afterwards -/
  past : Trigger → m Trigger
  /-- a token that something creates, before and after its words were changed -/
  token : Face → Face → m Face

section
variable {m : Type → Type} [Monad m]
set_option linter.unusedVariables false
"""


if __name__ == "__main__":
    new = generate()
    if "--check" in sys.argv:
        if not OUT.exists() or OUT.read_text() != new:
            sys.exit("MTG/TextChange.lean is out of date: run python3 scripts/textchange.py")
    else:
        OUT.write_text(new)
