import MTG.Test.SOS.White
import MTG.Test.SOS.Blue
import MTG.Test.SOS.Black
import MTG.Test.SOS.Red
import MTG.Test.SOS.Green
import MTG.Test.SOS.Gold
import MTG.Test.SOS.Other

/-! # Scenarios for Secrets of Strixhaven -/

namespace MTG.Test

def allSOS : List Test := SOS.white ++ SOS.blue ++ SOS.black ++ SOS.red ++ SOS.green ++ SOS.gold ++ SOS.other

end MTG.Test
