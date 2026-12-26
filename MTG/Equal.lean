import MTG.Syntax

/-!
# Comparing card text

Used to find out whether a position has come back (733.4) and which abilities an object still has.
-/

namespace MTG

deriving instance BEq for
  Effect, EnterHow, CopyExtra, Mode, Body, Mod, Replacement, Static, Activated, Triggered, Ability, Face

end MTG
