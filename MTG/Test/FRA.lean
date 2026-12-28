import MTG.Test.FRA.White
import MTG.Test.FRA.Blue
import MTG.Test.FRA.Black
import MTG.Test.FRA.Red
import MTG.Test.FRA.Green
import MTG.Test.FRA.Gold
import MTG.Test.FRA.Other

/-! # Scenarios for Reality Fracture -/

namespace MTG.Test

def allFRA : List Test := FRA.white ++ FRA.blue ++ FRA.black ++ FRA.red ++ FRA.green ++ FRA.gold ++ FRA.other

end MTG.Test
