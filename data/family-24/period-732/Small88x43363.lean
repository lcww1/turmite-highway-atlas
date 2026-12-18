import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall88x43363 88 0x1000000000001002003000000001002000000000001000001002000001000000001002003000001000000000001002003004005006007008000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008 26 "" 16384 6370
#last_grid gridSmall88x43363 runSmall88x43363

namespace Small88x43363
def rule := Lift.literal 87 [8, 18, 28, 38, 48, 57, 58, 59, 61, 65, 66, 68, 71, 73, 74, 75, 78, 79, 83, 84, 85, 87]
def split : Second.Split 8 := ⟨5,4,5,0,2,3,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-5,-22),.south⟩
def schedule := 0x1000000000001002003000000001002000000000001000001002000001000000001002003000001000000000001002003004005006007008000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008

theorem valid : Carrier.Law rule 88 schedule :=
  Lift.checked (k:=87) (rs:=[8, 18, 28, 38, 48, 57, 58, 59, 61, 65, 66, 68, 71, 73, 74, 75, 78, 79, 83, 84, 85, 87]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 8 rule :=
  Lift.compatible (k:=87) (rs:=[8, 18, 28, 38, 48, 57, 58, 59, 61, 65, 66, 68, 71, 73, 74, 75, 78, 79, 83, 84, 85, 87]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 88 schedule 6370 (start 26) gridSmall88x43363 := runSmall88x43363

theorem grid : Lift.gate 88 13 26 frame split 43901
    (Carrier.stop 88 schedule gridSmall88x43363) = true := by decide +kernel

theorem entered : Lift.Entry rule 43901 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 43901 (Lift.period 8) = turns split :=
  Lift.order (m:=8) (d:=split) (F:=frame) (w:=rule) (T:=43901) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (43901+i)) 732 (-2,-2) :=
  Lift.carried (m:=8) (d:=split) (F:=frame) (w:=rule) (T:=43901) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 43901 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small88x43363
