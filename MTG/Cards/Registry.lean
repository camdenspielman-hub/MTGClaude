import MTG.Cards.Prelude

/-!
# Declaring cards

`defcard 135 "Ajani's Pridemate" "{1}{W}" "Creature — Cat Soldier" 2/2 [ … ]` defines
`MTG.Cards.FDN.«Ajani's Pridemate»` in the namespace of its set and records its collector number, so
that `cards_in% FDN` can list everything that has been declared for a set.  Costs and type lines are
checked as they are read: a misspelled subtype is a compile-time error.

The other face of a card follows its front face.  For a double-faced card that transforms that's
`back "Name" "G" "Creature — Elf" 2/2 [ … ]`, where the second string gives the color indicator.  The others
have a mana cost there: `adventure`, `prepare` (the prepare spell of a preparation card, 723) and `other`
(the back of a modal double-faced card).  `reprint 264 "Evolving Wilds"` lists a card that was
declared for an earlier set.
-/

namespace MTG.Cards
open Lean Elab Command Term

/-- The set (the last part of the namespace), the collector number and the name of a declaration. -/
initialize cardExt : SimplePersistentEnvExtension (String × Nat × Name) (Array (String × Nat × Name)) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := Array.push
    addImportedFn := fun as => as.foldl (· ++ ·) #[]
  }

/-- A power may be printed with a minus sign. -/
syntax printedPower := ("-" noWs)? num

syntax cardStats := (ppSpace printedPower "/" num)? (&" loyalty " num)? (ppSpace term:max)?

syntax otherFace := &"back " <|> &"adventure " <|> &"prepare " <|> &"other "

syntax (name := cardDecl)
  "defcard " num str str str cardStats (ppLine otherFace str str str cardStats)? : command

syntax (name := reprintDecl) "reprint " num str : command

private def record (n : Nat) (card : Name) : CommandElabM Unit := do
  let set := match ← getCurrNamespace with | .str _ s => s | _ => ""
  modifyEnv (cardExt.addEntry · (set, n, card))

/-- `"WU"` as a list of colors. -/
private def colorLetters (s : TSyntax `str) : CommandElabM Term := do
  let colors ← s.getString.toList.mapM fun c => match c with
    | 'W' => `(Color.white) | 'U' => `(Color.blue) | 'B' => `(Color.black)
    | 'R' => `(Color.red) | 'G' => `(Color.green)
    | _ => throwErrorAt s "colors are written with the letters WUBRG"
  `([$(colors.toArray),*])

private def faceTerm (name line : TSyntax `str) (cost indicator : Term) (stats : TSyntax ``cardStats) :
    CommandElabM Term := do
  let `(cardStats| $[$p:printedPower / $t:num]? $[loyalty $l:num]? $[$abilities:term]?) := stats
    | throwUnsupportedSyntax
  let opt (x : Option (TSyntax `num)) : CommandElabM Term := match x with
    | some x => `(some $x)
    | none => `(none)
  let power ← match p with
    | some p => match p with
      | `(printedPower| -$n:num) => `(some (-$n))
      | `(printedPower| $n:num) => `(some $n)
      | _ => throwUnsupportedSyntax
    | none => `(none)
  let abilities ← match abilities with
    | some a => `(($a : List Ability))
    | none => `(([] : List Ability))
  `(({ name := $name, manaCost := $cost, line := types! $line, abilities := $abilities
       colorIndicator := $indicator
       power := $power, toughness := $(← opt t), loyalty := $(← opt l) } : Face))

@[command_elab cardDecl]
def elabDefcard : CommandElab := fun stx => do
  match stx with
  | `(defcard $n:num $name:str $cost:str $line:str $stats:cardStats
        $[$kind:otherFace $name':str $second:str $line':str $stats':cardStats]?) => do
    let id := mkIdentFrom name (Name.mkSimple name.getString)
    let costTerm (cost : TSyntax `str) : CommandElabM Term :=
      if cost.getString == "" then `(none) else `(some (mana! $cost))
    let front ← faceTerm name line (← costTerm cost) (← `([])) stats
    match kind, name', second, line', stats' with
    | some kind, some name', some second, some line', some stats' =>
      let word := (kind.raw.find? (·.isAtom)).elim "" (·.getAtomVal.trimAscii.toString)
      let layout : Term ← match word with
        | "back" => `(Layout.transforming)
        | "adventure" => `(Layout.adventure)
        | "prepare" => `(Layout.preparation)
        | _ => `(Layout.modalDoubleFaced)
      let other ← if word == "back" then faceTerm name' line' (← `(none)) (← colorLetters second) stats'
        else faceTerm name' line' (← costTerm second) (← `([])) stats'
      let front ← if word == "prepare" then `({ ($front : Face) with prepare := some $other }) else pure front
      elabCommand (← `(def $id : Card := { front := $front, back := some $other, layout := $layout }))
    | _, _, _, _, _ => elabCommand (← `(def $id : Card := { front := $front }))
    record n.getNat ((← getCurrNamespace) ++ id.getId)
  | _ => throwUnsupportedSyntax

@[command_elab reprintDecl]
def elabReprint : CommandElab := fun stx => do
  match stx with
  | `(reprint $n:num $name:str) => do
    match (cardExt.getState (← getEnv)).find? fun (_, _, c) => c.componentsRev.head? == some (.mkSimple name.getString) with
    | some (_, _, c) => record n.getNat c
    | none => throwErrorAt name "no card with this name has been declared"
  | _ => throwUnsupportedSyntax

/-- All cards declared for a set so far, with their collector numbers, in order. -/
elab "cards_in% " set:ident : term => do
  let cards := (cardExt.getState (← getEnv)).filter (·.1 == set.getId.toString)
  let items ← (cards.qsort fun a b => a.2.1 < b.2.1).mapM fun (_, n, c) =>
    `(($(quote n), $(mkIdent c)))
  elabTerm (← `(([$items,*] : List (Nat × Card)))) none

end MTG.Cards
