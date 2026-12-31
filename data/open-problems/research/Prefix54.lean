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

set_option maxHeartbeats 0
set_option maxRecDepth 200000

#quick_group checkedPrefix54 srNamed54p 1 13

namespace TurmiteLean.Highways.SingleRight.Blank.Pilot54
open KernelMachine Checked54 Compression

theorem through013 :
    iterate 52 13762560 (start 885) = srNamed54p13._end :=
  @Quick.blank 52 13762560 885 srNamed54p13._end
    (@Quick.join 52 983040 12779520 srNamed54p0._entry srNamed54p0._end
      srNamed54p13._end srNamed54p0 checkedPrefix54)

def Tail013 : Prop :=
  Quick.Block 52 158269440 srNamed54p13._end srNamed54p175._entry

theorem middleAfter013 (rest : Tail013) : Middle :=
  @Quick.join 52 12779520 158269440 srNamed54p0._end srNamed54p13._end
    srNamed54p175._entry checkedPrefix54 rest

theorem leastAfter013 (rest : Tail013) :
    Highway (fun i => orbit (word 52) (9352001986+i)) 2972 (-2,2) :=
  leastOfMiddle (middleAfter013 rest)

#print axioms through013
#print axioms middleAfter013
#print axioms leastAfter013
end TurmiteLean.Highways.SingleRight.Blank.Pilot54
