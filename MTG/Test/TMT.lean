import MTG.Test.TMT.White
import MTG.Test.TMT.Blue
import MTG.Test.TMT.Black
import MTG.Test.TMT.Red
import MTG.Test.TMT.Green
import MTG.Test.TMT.Gold
import MTG.Test.TMT.Other

/-! # Scenarios for Teenage Mutant Ninja Turtles -/

namespace MTG.Test

def allTMT : List Test := TMT.white ++ TMT.blue ++ TMT.black ++ TMT.red ++ TMT.green ++ TMT.gold ++ TMT.other

end MTG.Test
