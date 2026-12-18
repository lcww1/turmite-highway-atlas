import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall88x40420 88 0x1002000001002000000000001002000001002000001002003004005006007008009000001002000001002003004005006007008000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008 27 "" 16384 5006
#last_grid gridSmall88x40420 runSmall88x40420

namespace Small88x40420
def rule := Lift.literal 87 [8, 18, 28, 38, 48, 57, 60, 70, 73, 76, 77, 78, 81, 84, 85, 86, 87]
def split : Second.Split 8 := ⟨2,3,5,3,3,3,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-22,-2),.west⟩
def schedule := 0x1002000001002000000000001002000001002000001002003004005006007008009000001002000001002003004005006007008000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008

theorem valid : Carrier.Law rule 88 schedule :=
  Lift.checked (k:=87) (rs:=[8, 18, 28, 38, 48, 57, 60, 70, 73, 76, 77, 78, 81, 84, 85, 86, 87]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 8 rule :=
  Lift.compatible (k:=87) (rs:=[8, 18, 28, 38, 48, 57, 60, 70, 73, 76, 77, 78, 81, 84, 85, 86, 87]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 88 schedule 5006 (start 27) gridSmall88x40420 := runSmall88x40420

theorem grid : Lift.gate 88 33 27 frame split 40976
    (Carrier.stop 88 schedule gridSmall88x40420) = true := by decide +kernel

theorem entered : Lift.Entry rule 40976 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 40976 (Lift.period 8) = turns split :=
  Lift.order (m:=8) (d:=split) (F:=frame) (w:=rule) (T:=40976) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (40976+i)) 732 (-2,2) :=
  Lift.carried (m:=8) (d:=split) (F:=frame) (w:=rule) (T:=40976) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 40976 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small88x40420
