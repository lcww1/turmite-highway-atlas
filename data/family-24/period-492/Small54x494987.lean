import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall54x494987 54 0x5000000001002003000000001000001002003000001002000000001002000001002003004000001002003004005000001002003004005000001002003004005000001002003004005000001002003004 65 "" 16384 113313
#last_grid gridSmall54x494987 runSmall54x494987

namespace Small54x494987
def rule := Lift.literal 53 [4, 10, 16, 22, 28, 33, 36, 37, 40, 44, 46, 47, 51, 52]
def split : Second.Split 4 := ⟨1,1,1,0,1,3,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-53,45),.west⟩
def schedule := 0x5000000001002003000000001000001002003000001002000000001002000001002003004000001002003004005000001002003004005000001002003004005000001002003004005000001002003004

theorem valid : Carrier.Law rule 54 schedule :=
  Lift.checked (k:=53) (rs:=[4, 10, 16, 22, 28, 33, 36, 37, 40, 44, 46, 47, 51, 52]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 4 rule :=
  Lift.compatible (k:=53) (rs:=[4, 10, 16, 22, 28, 33, 36, 37, 40, 44, 46, 47, 51, 52]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 54 schedule 113313 (start 65) gridSmall54x494987 := runSmall54x494987

theorem grid : Lift.gate 54 45 65 frame split 495134
    (Carrier.stop 54 schedule gridSmall54x494987) = true := by decide +kernel

theorem entered : Lift.Entry rule 495134 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 495134 (Lift.period 4) = turns split :=
  Lift.order (m:=4) (d:=split) (F:=frame) (w:=rule) (T:=495134) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (495134+i)) 412 (-2,2) :=
  Lift.carried (m:=4) (d:=split) (F:=frame) (w:=rule) (T:=495134) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 495134 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small54x494987
