import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall88x17402 88 0x9000000001002003004000001000001000000000000001000000001000000001000000000001000001000000000001002003004005006007008000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008 11 "" 16384 2141
#last_grid gridSmall88x17402 runSmall88x17402

namespace Small88x17402
def rule := Lift.literal 87 [8, 18, 28, 38, 48, 57, 58, 59, 61, 63, 64, 65, 67, 68, 70, 71, 73, 74, 75, 76, 78, 80, 85, 86]
def split : Second.Split 8 := ⟨2,1,8,3,5,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(0,-17),.south⟩
def schedule := 0x9000000001002003004000001000001000000000000001000000001000000001000000000001000001000000000001002003004005006007008000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008

theorem valid : Carrier.Law rule 88 schedule :=
  Lift.checked (k:=87) (rs:=[8, 18, 28, 38, 48, 57, 58, 59, 61, 63, 64, 65, 67, 68, 70, 71, 73, 74, 75, 76, 78, 80, 85, 86]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 8 rule :=
  Lift.compatible (k:=87) (rs:=[8, 18, 28, 38, 48, 57, 58, 59, 61, 63, 64, 65, 67, 68, 70, 71, 73, 74, 75, 76, 78, 80, 85, 86]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 88 schedule 2141 (start 11) gridSmall88x17402 := runSmall88x17402

theorem grid : Lift.gate 88 13 11 frame split 17971
    (Carrier.stop 88 schedule gridSmall88x17402) = true := by decide +kernel

theorem entered : Lift.Entry rule 17971 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 17971 (Lift.period 8) = turns split :=
  Lift.order (m:=8) (d:=split) (F:=frame) (w:=rule) (T:=17971) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (17971+i)) 732 (-2,-2) :=
  Lift.carried (m:=8) (d:=split) (F:=frame) (w:=rule) (T:=17971) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 17971 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small88x17402
