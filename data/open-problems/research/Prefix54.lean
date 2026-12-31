import Middle54
import TurmiteLean.Highways.SingleRight.Finite54.Part001
import TurmiteLean.Highways.SingleRight.Finite54.Part002
import TurmiteLean.Highways.SingleRight.Finite54.Part003
import TurmiteLean.Highways.SingleRight.Finite54.Part004
import TurmiteLean.Highways.SingleRight.Finite54.Part005
import TurmiteLean.Highways.SingleRight.Finite54.Part006
import TurmiteLean.Highways.SingleRight.Finite54.Part007
import TurmiteLean.Highways.SingleRight.Finite54.Part008
import TurmiteLean.Highways.SingleRight.Finite54.Part009
import TurmiteLean.Highways.SingleRight.Finite54.Part010
import TurmiteLean.Highways.SingleRight.Finite54.Part011
import TurmiteLean.Highways.SingleRight.Finite54.Part012
import TurmiteLean.Highways.SingleRight.Finite54.Part013
import TurmiteLean.Highways.SingleRight.Finite54.Part014
import TurmiteLean.Highways.SingleRight.Finite54.Part015
import TurmiteLean.Highways.SingleRight.Finite54.Part016
import TurmiteLean.Highways.SingleRight.Finite54.Part017
import TurmiteLean.Highways.SingleRight.Finite54.Part018

set_option maxHeartbeats 0
set_option maxRecDepth 200000

#quick_group checkedPrefix54 srNamed54p 1 18

namespace TurmiteLean.Highways.SingleRight.Blank.Pilot54
open KernelMachine Checked54 Compression

theorem through018 :
    iterate 52 18677760 (start 885) = srNamed54p18._end :=
  @Quick.blank 52 18677760 885 srNamed54p18._end
    (@Quick.join 52 983040 17694720 srNamed54p0._entry srNamed54p0._end
      srNamed54p18._end srNamed54p0 checkedPrefix54)

def Tail018 : Prop :=
  Quick.Block 52 153354240 srNamed54p18._end srNamed54p175._entry

theorem middleAfter018 (rest : Tail018) : Middle :=
  @Quick.join 52 17694720 153354240 srNamed54p0._end srNamed54p18._end
    srNamed54p175._entry checkedPrefix54 rest

theorem leastAfter018 (rest : Tail018) :
    Highway (fun i => orbit (word 52) (9352001986+i)) 2972 (-2,2) :=
  leastOfMiddle (middleAfter018 rest)

#print axioms through018
#print axioms middleAfter018
#print axioms leastAfter018
end TurmiteLean.Highways.SingleRight.Blank.Pilot54
