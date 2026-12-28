import MTG.TextChange

/-!
# Changing and reading the text of a card (612, 903.4)
-/

namespace MTG

/-- The basic land types, which are the only ones that a color goes with (305.6). -/
def LandType.basics : List (String × LandType) :=
  [("Plains", .plains), ("Island", .island), ("Swamp", .swamp), ("Mountain", .mountain), ("Forest", .forest)]

namespace Reword

/-- Text can't be nested more deeply than this. -/
def depth : Nat := 200

def onColor (r : Reword) (c : Color) : Color := match r with
  | .color a b => if c == a then b else c
  | _ => c

def onLand (r : Reword) (t : LandType) : LandType := match r with
  | .land a b => if t == a then b else t
  | _ => t

def onCreature (r : Reword) (t : CreatureType) : CreatureType := match r with
  | .creature a b => if t == a then b else t
  | _ => t

def onSubtype (r : Reword) : Subtype → Subtype
  | .land t => .land (r.onLand t)
  | .creature t => .creature (r.onCreature t)
  | t => t

/-- The name that an effect gives to a token by listing its creature types (111.4). -/
def tokenName (f : Face) : String :=
  " ".intercalate (f.line.subtypes.filterMap fun
    | .creature t => CreatureType.table.findSome? fun (n, u) => if u == t then some n else none
    | _ => none)

/-- Only words used in the right way are changed: a color word but not a mana symbol, a subtype but not
the name of a card.  The name of a token changes along with its creature types. -/
@[cr "612.1" "612.2" "612.2a"]
def words (r : Reword) : Words Id where
  color := r.onColor
  subtype := r.onSubtype
  creature := r.onCreature
  land := r.onLand
  symbol := id
  mana := id
  number := id
  integer := id
  stat := id
  past := id
  token old new := if old.name == tokenName old then { new with name := tokenName new } else new

end Reword

@[cr "612.1" "612.2"]
def Ability.reword (r : Reword) (a : Ability) : Ability := Ability.walk (m := Id) r.words Reword.depth a

/-- Writes down the color of every mana symbol. -/
def symbolReader : Words (StateM (List Color)) where
  color := pure
  subtype := pure
  creature := pure
  land := pure
  number := pure
  integer := pure
  stat := pure
  past := pure
  symbol s := do
    let cs := Color.all.filter (ManaCost.colors [s]).contains
    modify (· ++ cs)
    return s
  mana t := do
    if let .color c := t then modify (· ++ [c])
    return t
  token _ new := pure new

/-- The colors of a card for a Commander deck: those of the mana symbols in its mana cost and rules text, of
its color indicator, and those that its characteristic-defining abilities give it. -/
@[cr "903.4"]
def Card.colorIdentity (c : Card) : List Color :=
  let face (f : Face) : List Color :=
    let (_, inText) := (f.abilities.mapM (Ability.walk symbolReader Reword.depth)).run []
    let defined := f.abilities.flatMap fun
      | .static (.defines ms) .. => ms.flatMap fun | .setColors cs | .addColors cs => cs | _ => []
      | _ => []
    (f.manaCost.getD []).colors ++ f.colorIndicator ++ defined ++ inText
  let all := face c.front ++ (c.back.map face).getD []
  Color.all.filter all.contains

end MTG
