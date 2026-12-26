import MTG.Subtypes

/-!
# Colors, mana, and the type line

Rules 105 (Colors), 106 (Mana), 107.4 (mana symbols), 202 (Mana Cost and Color), 205 (Type Line).
-/

namespace MTG

/-! ## Colors and mana types -/

/-- The five colors. Colorless is not a color (105.2c), so it is not a constructor here. -/
@[cr "105.1" "106.1a"]
inductive Color where
  | white | blue | black | red | green
  deriving DecidableEq, Repr, Inhabited, Ord, Lean.ToExpr

def Color.all : List Color := [.white, .blue, .black, .red, .green]

/-- The six types of mana. -/
@[cr "106.1b"]
inductive ManaType where
  | color (c : Color)
  | colorless
  deriving DecidableEq, Repr, Inhabited, Lean.ToExpr

def ManaType.all : List ManaType := Color.all.map .color ++ [.colorless]

/-! ## Mana symbols and costs -/

/-- Mana symbols as they appear in costs. -/
@[cr "107.4" "107.4a" "107.4b" "107.4c" "107.4e" "107.4f" "107.4h"]
inductive ManaSymbol where
  /-- `{W}` … `{G}` -/
  | colored (c : Color)
  /-- `{C}` -/
  | colorless
  /-- `{n}` -/
  | generic (n : Nat)
  /-- `{X}` -/
  | x
  /-- `{W/U}` -/
  | hybrid (a b : Color)
  /-- `{2/W}` -/
  | monoHybrid (n : Nat) (c : Color)
  /-- `{C/W}` -/
  | colorlessHybrid (c : Color)
  /-- `{W/P}` -/
  | phyrexian (c : Color)
  /-- `{W/U/P}` -/
  | hybridPhyrexian (a b : Color)
  /-- `{S}` -/
  | snow
  deriving DecidableEq, Repr, Inhabited, Lean.ToExpr

/-- A mana cost: a multiset of symbols, kept in printed order. -/
@[cr "202.1"]
abbrev ManaCost := List ManaSymbol

/-- The colors a symbol contributes to the color of an object. A hybrid symbol is all of its
component colors. -/
@[cr "202.2" "202.2d" "107.4e" "107.4f"]
def ManaSymbol.colors : ManaSymbol → List Color
  | .colored c | .monoHybrid _ c | .colorlessHybrid c | .phyrexian c => [c]
  | .hybrid a b | .hybridPhyrexian a b => [a, b]
  | .colorless | .generic _ | .x | .snow => []

/-- Mana value of one symbol, given the value of X. Hybrid symbols count their largest component;
each Phyrexian symbol counts 1. -/
@[cr "202.3" "202.3e" "202.3f" "202.3g"]
def ManaSymbol.manaValue (x : Nat) : ManaSymbol → Nat
  | .generic n => n
  | .x => x
  | .monoHybrid n _ => max n 1
  | _ => 1

/-- Mana value of a cost. Off the stack X is 0 (107.3g, 202.3e). -/
@[cr "202.3" "202.3e" "107.3g"]
def ManaCost.manaValue (m : ManaCost) (x : Nat := 0) : Nat :=
  m.foldr (fun s acc => s.manaValue x + acc) 0

/-- Colors of an object from the colored symbols in its cost, in WUBRG order. -/
@[cr "202.2" "105.2"]
def ManaCost.colors (m : ManaCost) : List Color :=
  Color.all.filter fun c => m.any fun s => s.colors.contains c

def ManaCost.hasX (m : ManaCost) : Bool := m.contains .x

/-! ## Card types, supertypes, subtypes -/

@[cr "205.2a" "300.1"]
inductive CardType where
  | artifact | battle | conspiracy | creature | dungeon | enchantment | instant | kindred | land
  | phenomenon | plane | planeswalker | scheme | sorcery | vanguard
  deriving DecidableEq, Repr, Inhabited, Ord, Lean.ToExpr

@[cr "205.4a"]
inductive Supertype where
  | basic | legendary | ongoing | snow | world
  deriving DecidableEq, Repr, Inhabited, Ord, Lean.ToExpr

@[cr "205.3q" "310.3"]
inductive BattleType where
  | siege
  deriving DecidableEq, Repr, Inhabited, Ord, Lean.ToExpr

/-- A subtype carries the card type it is correlated with, so a subtype list can never confuse the
artifact type Sphere with a land type. -/
@[cr "205.3" "205.3b" "205.3c" "308.2"]
inductive Subtype where
  | artifact (t : ArtifactType)
  | battle (t : BattleType)
  | creature (t : CreatureType)
  | enchantment (t : EnchantmentType)
  | land (t : LandType)
  | planeswalker (t : PlaneswalkerType)
  | spell (t : SpellType)
  deriving DecidableEq, Repr, Inhabited, Lean.ToExpr

instance : Coe ArtifactType Subtype := ⟨.artifact⟩
instance : Coe CreatureType Subtype := ⟨.creature⟩
instance : Coe EnchantmentType Subtype := ⟨.enchantment⟩
instance : Coe LandType Subtype := ⟨.land⟩
instance : Coe PlaneswalkerType Subtype := ⟨.planeswalker⟩
instance : Coe SpellType Subtype := ⟨.spell⟩

/-- Which card types a subtype may accompany. Creature types are shared with kindreds and spell types
are shared by instants and sorceries. -/
@[cr "205.3d" "205.3g" "205.3h" "205.3i" "205.3j" "205.3k" "205.3m" "308.2"]
def Subtype.fits : Subtype → CardType → Bool
  | .artifact _, .artifact | .battle _, .battle | .creature _, .creature | .creature _, .kindred
  | .enchantment _, .enchantment | .land _, .land | .planeswalker _, .planeswalker
  | .spell _, .instant | .spell _, .sorcery => true
  | _, _ => false

@[cr "110.4"]
def CardType.isPermanent : CardType → Bool
  | .artifact | .battle | .creature | .enchantment | .land | .planeswalker => true
  | _ => false

/-- The basic land types, each paired with the color its intrinsic mana ability produces. -/
@[cr "305.6"]
def LandType.basicColor? : LandType → Option Color
  | .plains => some .white
  | .island => some .blue
  | .swamp => some .black
  | .mountain => some .red
  | .forest => some .green
  | _ => none

def Subtype.isBasicLandType : Subtype → Bool
  | .land t => t.basicColor?.isSome
  | _ => false

/-- A parsed type line. -/
@[cr "205.1"]
structure TypeLine where
  supertypes : List Supertype := []
  types : List CardType := []
  subtypes : List Subtype := []
  deriving DecidableEq, Repr, Inhabited, Lean.ToExpr

/-! ## Reading printed text -/

namespace Parse

def colorLetter? : Char → Option Color
  | 'W' => some .white | 'U' => some .blue | 'B' => some .black
  | 'R' => some .red | 'G' => some .green | _ => none

/-- Read the inside of one pair of braces, e.g. `2/W`. -/
def symbol? (s : String) : Option ManaSymbol :=
  match s.splitOn "/" with
  | [a] =>
    if let some n := a.toNat? then some (.generic n) else
    match a.toList with
    | ['X'] => some .x
    | ['C'] => some .colorless
    | ['S'] => some .snow
    | [c] => (colorLetter? c).map .colored
    | _ => none
  | [a, b] =>
    match a.toNat?, a.toList, b.toList with
    | some n, _, [c] => (colorLetter? c).map (.monoHybrid n)
    | _, ['C'], [c] => (colorLetter? c).map .colorlessHybrid
    | _, [c], ['P'] => (colorLetter? c).map .phyrexian
    | _, [c], [d] => do return .hybrid (← colorLetter? c) (← colorLetter? d)
    | _, _, _ => none
  | [a, b, "P"] =>
    match a.toList, b.toList with
    | [c], [d] => do return .hybridPhyrexian (← colorLetter? c) (← colorLetter? d)
    | _, _ => none
  | _ => none

/-- Read a printed cost such as `{2}{W}{U/R}`. -/
def manaCost? (s : String) : Option ManaCost :=
  if s.isEmpty then some [] else
  if !s.startsWith "{" || !s.endsWith "}" then none else
  ((s.splitOn "{").drop 1).mapM fun part =>
    match part.splitOn "}" with
    | [body, ""] => symbol? body
    | _ => none

def supertypeTable : List (String × Supertype) :=
  [("Basic", .basic), ("Legendary", .legendary), ("Ongoing", .ongoing), ("Snow", .snow),
   ("World", .world)]

def cardTypeTable : List (String × CardType) :=
  [("Artifact", .artifact), ("Battle", .battle), ("Conspiracy", .conspiracy),
   ("Creature", .creature), ("Dungeon", .dungeon), ("Enchantment", .enchantment),
   ("Instant", .instant), ("Kindred", .kindred), ("Land", .land), ("Phenomenon", .phenomenon),
   ("Plane", .plane), ("Planeswalker", .planeswalker), ("Scheme", .scheme), ("Sorcery", .sorcery),
   ("Vanguard", .vanguard)]

/-- Look a subtype up among the lists that fit one of the given card types. -/
def subtype? (types : List CardType) (w : String) : Option Subtype :=
  let all : List Subtype :=
    ((CreatureType.table.lookup w).map Subtype.creature).toList
    ++ ((ArtifactType.table.lookup w).map Subtype.artifact).toList
    ++ ((LandType.table.lookup w).map Subtype.land).toList
    ++ ((EnchantmentType.table.lookup w).map Subtype.enchantment).toList
    ++ ((PlaneswalkerType.table.lookup w).map Subtype.planeswalker).toList
    ++ ((SpellType.table.lookup w).map Subtype.spell).toList
    ++ (if w == "Siege" then [Subtype.battle .siege] else [])
  all.find? fun s => types.any s.fits

/-- Read a printed type line such as `Legendary Creature — Elf Warrior`. -/
def typeLine? (s : String) : Option TypeLine := do
  let (front, back) ← match s.splitOn " — " with
    | [a] => some (a, [])
    | [a, b] => some (a, b.splitOn " ")
    | _ => none
  let words := front.splitOn " "
  let supers := words.filterMap (supertypeTable.lookup ·)
  let types := words.filterMap (cardTypeTable.lookup ·)
  guard (supers.length + types.length == words.length)
  let rec subs : List String → Option (List Subtype)
    | [] => some []
    | "Time" :: "Lord" :: rest => do return .creature .timeLord :: (← subs rest)
    | w :: rest => do return (← subtype? types w) :: (← subs rest)
  return { supertypes := supers, types, subtypes := ← subs back }

end Parse

open Lean Elab Term Meta in
/-- `mana! "{1}{G}"`: a mana cost, checked at compile time. -/
elab "mana!" s:str : term => do
  match Parse.manaCost? s.getString with
  | some m => mkExpectedTypeHint (toExpr (α := List ManaSymbol) m) (mkConst ``ManaCost)
  | none => throwErrorAt s "not a mana cost: {s.getString}"

open Lean Elab Term in
/-- `types! "Creature — Elf Druid"`: a type line, checked at compile time against rule 205. -/
elab "types!" s:str : term => do
  match Parse.typeLine? s.getString with
  | some t => return toExpr t
  | none => throwErrorAt s "not a type line: {s.getString}"

end MTG
