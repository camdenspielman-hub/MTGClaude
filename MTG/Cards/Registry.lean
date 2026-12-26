import MTG.Cards.Prelude

/-!
# Declaring cards

`defcard 135 "Ajani's Pridemate" "{1}{W}" "Creature — Cat Soldier" 2/2 [ … ]` defines
`MTG.Cards.«Ajani's Pridemate»` and records its collector number, so that `cards_in% FDN` can list
everything that has been declared for a set.  Costs and type lines are checked as they are read: a
misspelled subtype is a compile-time error.
-/

namespace MTG.Cards
open Lean Elab Command Term

initialize cardExt : SimplePersistentEnvExtension (Nat × Name) (Array (Nat × Name)) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := Array.push
    addImportedFn := fun as => as.foldl (· ++ ·) #[]
  }

syntax (name := cardDecl)
  "defcard " num str str str (ppSpace num "/" num)? (&" loyalty " num)? (ppSpace term:max)? : command

@[command_elab cardDecl]
def elabDefcard : CommandElab := fun stx => do
  match stx with
  | `(defcard $n:num $name:str $cost:str $line:str $[$p:num / $t:num]? $[loyalty $l:num]?
        $[$abilities:term]?) => do
    let id := mkIdentFrom name (Name.mkSimple name.getString)
    let opt (x : Option (TSyntax `num)) : CommandElabM Term := match x with
      | some x => `(some $x)
      | none => `(none)
    let cost ← if cost.getString == "" then `(none) else `(some (mana! $cost))
    let abilities ← match abilities with
      | some a => `(($a : List Ability))
      | none => `(([] : List Ability))
    elabCommand (← `(def $id : Card := { front := {
      name := $name, manaCost := $cost, line := types! $line, abilities := $abilities
      power := $(← opt p), toughness := $(← opt t), loyalty := $(← opt l) } }))
    let full := (← getCurrNamespace) ++ id.getId
    modifyEnv (cardExt.addEntry · (n.getNat, full))
  | _ => throwUnsupportedSyntax

/-- All cards declared with `defcard` so far, with their collector numbers, in order. -/
elab "all_cards%" : term => do
  let cards := (cardExt.getState (← getEnv)).qsort fun a b => a.1 < b.1
  let items ← cards.mapM fun (n, c) => `(($(quote n), $(mkIdent c)))
  elabTerm (← `(([$items,*] : List (Nat × Card)))) none

end MTG.Cards
