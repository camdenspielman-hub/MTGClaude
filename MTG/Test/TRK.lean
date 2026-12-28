import MTG.Test.TRK.White
import MTG.Test.TRK.Blue
import MTG.Test.TRK.Black
import MTG.Test.TRK.Red
import MTG.Test.TRK.Green
import MTG.Test.TRK.Gold
import MTG.Test.TRK.Other

/-! # Scenarios for Star Trek -/

namespace MTG.Test

def allTRK : List Test := TRK.white ++ TRK.blue ++ TRK.black ++ TRK.red ++ TRK.green ++ TRK.gold ++ TRK.other

end MTG.Test
