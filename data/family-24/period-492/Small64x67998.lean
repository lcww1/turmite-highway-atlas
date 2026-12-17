import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall64x67998 64 0x600000100200300000100200000000000100200300400500000000000100200300400500600700800900a00b000001002003004005006000001002003004005006000001002003004005006000001002003004005006000001002003004005 25 "" 16384 11088
#last_grid gridSmall64x67998 runSmall64x67998

namespace Small64x67998
def rule := Lift.literal 63 [5, 12, 19, 26, 33, 45, 46, 47, 53, 54, 55, 58, 62]
def split : Second.Split 5 := ⟨2,2,2,0,1,3,rfl,rfl,rfl⟩
def frame : Frame := ⟨(3,-24),.south⟩
def schedule := 0x600000100200300000100200000000000100200300400500000000000100200300400500600700800900a00b000001002003004005006000001002003004005006000001002003004005006000001002003004005006000001002003004005

theorem valid : Carrier.Law rule 64 schedule :=
  Lift.checked (k:=63) (rs:=[5, 12, 19, 26, 33, 45, 46, 47, 53, 54, 55, 58, 62]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 5 rule :=
  Lift.compatible (k:=63) (rs:=[5, 12, 19, 26, 33, 45, 46, 47, 53, 54, 55, 58, 62]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 64 schedule 11088 (start 25) gridSmall64x67998 := runSmall64x67998

theorem grid : Lift.gate 64 13 25 frame split 68353
    (Carrier.stop 64 schedule gridSmall64x67998) = true := by decide +kernel

theorem entered : Lift.Entry rule 68353 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 68353 (Lift.period 5) = turns split :=
  Lift.order (m:=5) (d:=split) (F:=frame) (w:=rule) (T:=68353) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (68353+i)) 492 (-2,-2) :=
  Lift.carried (m:=5) (d:=split) (F:=frame) (w:=rule) (T:=68353) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 68353 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small64x67998
