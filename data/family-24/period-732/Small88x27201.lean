import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall88x27201 88 0x1000001000000000001002003000001000001002003004005006000001000000001000001002003000000000001002003004005006007008000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008 12 "" 16384 3054
#last_grid gridSmall88x27201 runSmall88x27201

namespace Small88x27201
def rule := Lift.literal 87 [8, 18, 28, 38, 48, 57, 58, 59, 63, 65, 66, 68, 75, 77, 81, 82, 83, 85, 87]
def split : Second.Split 8 := ⟨0,4,7,5,2,1,rfl,rfl,rfl⟩
def frame : Frame := ⟨(23,-7),.east⟩
def schedule := 0x1000001000000000001002003000001000001002003004005006000001000000001000001002003000000000001002003004005006007008000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008

theorem valid : Carrier.Law rule 88 schedule :=
  Lift.checked (k:=87) (rs:=[8, 18, 28, 38, 48, 57, 58, 59, 63, 65, 66, 68, 75, 77, 81, 82, 83, 85, 87]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 8 rule :=
  Lift.compatible (k:=87) (rs:=[8, 18, 28, 38, 48, 57, 58, 59, 63, 65, 66, 68, 75, 77, 81, 82, 83, 85, 87]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 88 schedule 3054 (start 12) gridSmall88x27201 := runSmall88x27201

theorem grid : Lift.gate 88 20 12 frame split 27838
    (Carrier.stop 88 schedule gridSmall88x27201) = true := by decide +kernel

theorem entered : Lift.Entry rule 27838 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 27838 (Lift.period 8) = turns split :=
  Lift.order (m:=8) (d:=split) (F:=frame) (w:=rule) (T:=27838) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (27838+i)) 732 (2,-2) :=
  Lift.carried (m:=8) (d:=split) (F:=frame) (w:=rule) (T:=27838) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 27838 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small88x27201
