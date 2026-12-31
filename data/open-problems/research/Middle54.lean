import TurmiteLean.Highways.SingleRight.Finite54.Part000
import TurmiteLean.Highways.SingleRight.Finite54.Entrance

/- A conditional reduction only. The missing block spans Parts 001 through 174.
The two ends are the actual named grids of the checked part modules. -/
namespace TurmiteLean.Highways.SingleRight.Blank.Pilot54
open KernelMachine Checked54 Compression

set_option maxHeartbeats 0
set_option maxRecDepth 200000

def Middle : Prop :=
  Quick.Block 52 171048960 srNamed54p0._end srNamed54p175._entry

theorem fromBlank (mid : Middle) :
    iterate 52 172190464 (start 885) = srNamed54p175._end :=
  @Quick.blank 52 172190464 885 srNamed54p175._end
    (@Quick.join 52 172032000 158464 srNamed54p0._entry srNamed54p175._entry srNamed54p175._end
      (@Quick.join 52 983040 171048960 srNamed54p0._entry srNamed54p0._end
        srNamed54p175._entry srNamed54p0 mid) srNamed54p175)

theorem recordedOfMiddle (mid : Middle) : reading.Recorded :=
  Horizontal.confirm reading 885 236 172190464 (by decide) (fromBlank mid) grid_ok strip_ok

theorem leastOfMiddle (mid : Middle) :
    Highway (fun i => orbit (word 52) (9352001986+i)) 2972 (-2,2) :=
  (reading.sound (by decide +kernel) (recordedOfMiddle mid)).2

theorem periodOfMiddle (mid : Middle) : HasPeriod (54-2) (56*54-52) :=
  ⟨_,_,leastOfMiddle mid⟩

#print axioms fromBlank
#print axioms recordedOfMiddle
#print axioms leastOfMiddle
#print axioms periodOfMiddle
end TurmiteLean.Highways.SingleRight.Blank.Pilot54
