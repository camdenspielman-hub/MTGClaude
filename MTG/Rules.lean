import Lean

/-!
# Citing the Comprehensive Rules

`@[cr "704.5a"]` tags a definition or theorem with the numbered rule(s) it formalizes.  The tags are
collected in an environment extension, so `MTG.Coverage` can compare what has been formalized with
the list of rule numbers in the document itself.
-/

namespace MTG.Rules
open Lean

/-- One citation: the declaration and the rule number it formalizes. -/
structure Citation where
  decl : Name
  rule : String
  deriving Inhabited, Repr

initialize citationExt : SimplePersistentEnvExtension Citation (Array Citation) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := Array.push
    addImportedFn := fun as => as.foldl (· ++ ·) #[]
  }

/-- A rule number is `ddd`, `ddd.n` or `ddd.nx`, e.g. `704.5aa`. -/
def isRuleNumber (s : String) : Bool :=
  match s.splitOn "." with
  | [a] => a.length == 3 && a.all Char.isDigit
  | [a, b] =>
    let digits := b.toList.takeWhile Char.isDigit
    let rest := b.toList.dropWhile Char.isDigit
    a.length == 3 && a.all Char.isDigit && !digits.isEmpty
      && rest.length ≤ 2 && rest.all Char.isLower
  | _ => false

/-- `@[cr "508.1a" "702.3b"]` records which rules a declaration formalizes. -/
syntax (name := crAttr) "cr" (ppSpace str)+ : attr

initialize registerBuiltinAttribute {
  name := `crAttr
  descr := "the Comprehensive Rules formalized by this declaration"
  add := fun decl stx _ => do
    match stx with
    | `(attr| cr $[$rules]*) =>
      for r in rules do
        let num := r.getString
        unless isRuleNumber num do
          throwErrorAt r "'{num}' is not a rule number"
        modifyEnv (citationExt.addEntry · { decl, rule := num })
    | _ => throwError "unexpected cr attribute"
}

/-- All citations visible in an environment. -/
def citations (env : Environment) : Array Citation := citationExt.getState env

end MTG.Rules
