import Middle54
import TurmiteLean.Highways.SingleRight.Finite54.Part001
import TurmiteLean.Highways.SingleRight.Finite54.Part002
import TurmiteLean.Highways.SingleRight.Finite54.Part003
import TurmiteLean.Highways.SingleRight.Finite54.Part004
import TurmiteLean.Highways.SingleRight.Finite54.Part005
import TurmiteLean.Highways.SingleRight.Finite54.Part006

set_option maxHeartbeats 0
set_option maxRecDepth 200000

#quick_group checkedPrefix54 srNamed54p 1 6

namespace TurmiteLean.Highways.SingleRight.Blank.Pilot54
open KernelMachine Checked54 Compression

theorem through006 :
    iterate 52 6881280 (start 885) = srNamed54p6._end :=
  @Quick.blank 52 6881280 885 srNamed54p6._end
    (@Quick.join 52 983040 5898240 srNamed54p0._entry srNamed54p0._end
      srNamed54p6._end srNamed54p0 checkedPrefix54)

def Tail006 : Prop :=
  Quick.Block 52 165150720 srNamed54p6._end srNamed54p175._entry

theorem middleAfter006 (rest : Tail006) : Middle :=
  @Quick.join 52 5898240 165150720 srNamed54p0._end srNamed54p6._end
    srNamed54p175._entry checkedPrefix54 rest

theorem leastAfter006 (rest : Tail006) :
    Highway (fun i => orbit (word 52) (9352001986+i)) 2972 (-2,2) :=
  leastOfMiddle (middleAfter006 rest)

#print axioms through006
#print axioms middleAfter006
#print axioms leastAfter006
end TurmiteLean.Highways.SingleRight.Blank.Pilot54
