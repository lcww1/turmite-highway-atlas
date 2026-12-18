import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall88x47688 88 0x1002000000000000000001000000001002003000000000001002003004005006000000000000000001000000001002003004005006007008000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008 17 "" 16384 7063
#last_grid gridSmall88x47688 runSmall88x47688

namespace Small88x47688
def rule := Lift.literal 87 [8, 18, 28, 38, 48, 57, 58, 60, 61, 62, 63, 64, 71, 72, 73, 77, 78, 80, 81, 82, 83, 84, 87]
def split : Second.Split 8 := ⟨1,0,3,4,6,5,rfl,rfl,rfl⟩
def frame : Frame := ⟨(25,4),.north⟩
def schedule := 0x1002000000000000000001000000001002003000000000001002003004005006000000000000000001000000001002003004005006007008000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008

theorem valid : Carrier.Law rule 88 schedule :=
  Lift.checked (k:=87) (rs:=[8, 18, 28, 38, 48, 57, 58, 60, 61, 62, 63, 64, 71, 72, 73, 77, 78, 80, 81, 82, 83, 84, 87]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 8 rule :=
  Lift.compatible (k:=87) (rs:=[8, 18, 28, 38, 48, 57, 58, 60, 61, 62, 63, 64, 71, 72, 73, 77, 78, 80, 81, 82, 83, 84, 87]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 88 schedule 7063 (start 17) gridSmall88x47688 := runSmall88x47688

theorem grid : Lift.gate 88 23 17 frame split 47925
    (Carrier.stop 88 schedule gridSmall88x47688) = true := by decide +kernel

theorem entered : Lift.Entry rule 47925 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 47925 (Lift.period 8) = turns split :=
  Lift.order (m:=8) (d:=split) (F:=frame) (w:=rule) (T:=47925) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (47925+i)) 732 (2,2) :=
  Lift.carried (m:=8) (d:=split) (F:=frame) (w:=rule) (T:=47925) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 47925 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small88x47688
