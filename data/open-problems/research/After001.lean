import Middle54
import TurmiteLean.Highways.SingleRight.Finite54.Part001

namespace TurmiteLean.Highways.SingleRight.Blank.Pilot54
open KernelMachine Checked54 Compression

set_option maxHeartbeats 0
set_option maxRecDepth 200000

theorem through001 :
    iterate 52 1966080 (start 885) = srNamed54p1._end :=
  @Quick.blank 52 1966080 885 srNamed54p1._end
    (@Quick.join 52 983040 983040 srNamed54p0._entry srNamed54p0._end
      srNamed54p1._end srNamed54p0 srNamed54p1)

def Remaining : Prop :=
  Quick.Block 52 170065920 srNamed54p1._end srNamed54p175._entry

theorem middleOfRemaining (rest : Remaining) : Middle :=
  @Quick.join 52 983040 170065920 srNamed54p0._end srNamed54p1._end
    srNamed54p175._entry srNamed54p1 rest

theorem leastOfRemaining (rest : Remaining) :
    Highway (fun i => orbit (word 52) (9352001986+i)) 2972 (-2,2) :=
  leastOfMiddle (middleOfRemaining rest)

#print axioms through001
#print axioms middleOfRemaining
#print axioms leastOfRemaining
end TurmiteLean.Highways.SingleRight.Blank.Pilot54
