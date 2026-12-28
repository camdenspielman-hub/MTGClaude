import MTG.Test.MSH.White
import MTG.Test.MSH.Blue
import MTG.Test.MSH.Black
import MTG.Test.MSH.Red
import MTG.Test.MSH.Green
import MTG.Test.MSH.Gold
import MTG.Test.MSH.Other

/-! # Scenarios for Marvel Super Heroes -/

namespace MTG.Test

def allMSH : List Test := MSH.white ++ MSH.blue ++ MSH.black ++ MSH.red ++ MSH.green ++ MSH.gold ++ MSH.other

end MTG.Test
