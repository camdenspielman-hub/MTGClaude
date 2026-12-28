import MTG.Test.HOB.White
import MTG.Test.HOB.Blue
import MTG.Test.HOB.Black
import MTG.Test.HOB.Red
import MTG.Test.HOB.Green
import MTG.Test.HOB.Gold
import MTG.Test.HOB.Other

/-! # Scenarios for The Hobbit -/

namespace MTG.Test

def allHOB : List Test := HOB.white ++ HOB.blue ++ HOB.black ++ HOB.red ++ HOB.green ++ HOB.gold ++ HOB.other

end MTG.Test
