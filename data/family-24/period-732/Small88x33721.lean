import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall88x33721 88 0x100200000000100000100000000000100200300000000000100000100000100000000100000100000000100200300400500600700800900a000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008 28 "" 16384 4515
#last_grid gridSmall88x33721 runSmall88x33721

namespace Small88x33721
def rule := Lift.literal 87 [8, 18, 28, 38, 48, 59, 60, 62, 64, 65, 67, 69, 71, 72, 73, 77, 78, 79, 81, 83, 84, 87]
def split : Second.Split 8 := ⟨5,2,2,0,4,6,rfl,rfl,rfl⟩
def frame : Frame := ⟨(1,20),.north⟩
def schedule := 0x100200000000100000100000000000100200300000000000100000100000100000000100000100000000100200300400500600700800900a000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008

theorem valid : Carrier.Law rule 88 schedule :=
  Lift.checked (k:=87) (rs:=[8, 18, 28, 38, 48, 59, 60, 62, 64, 65, 67, 69, 71, 72, 73, 77, 78, 79, 81, 83, 84, 87]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 8 rule :=
  Lift.compatible (k:=87) (rs:=[8, 18, 28, 38, 48, 59, 60, 62, 64, 65, 67, 69, 71, 72, 73, 77, 78, 79, 81, 83, 84, 87]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 88 schedule 4515 (start 28) gridSmall88x33721 := runSmall88x33721

theorem grid : Lift.gate 88 13 28 frame split 34557
    (Carrier.stop 88 schedule gridSmall88x33721) = true := by decide +kernel

theorem entered : Lift.Entry rule 34557 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 34557 (Lift.period 8) = turns split :=
  Lift.order (m:=8) (d:=split) (F:=frame) (w:=rule) (T:=34557) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (34557+i)) 732 (2,2) :=
  Lift.carried (m:=8) (d:=split) (F:=frame) (w:=rule) (T:=34557) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 34557 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small88x33721
