import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall73x19983 73 0x1000001002000000001002003004000000001002000001000001000001002000000001002003000001002003004005006000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006 19 "" 16384 2783
#last_grid gridSmall73x19983 runSmall73x19983

namespace Small73x19983
def rule := Lift.literal 72 [6, 14, 22, 30, 38, 45, 49, 50, 53, 55, 57, 60, 61, 66, 67, 70, 72]
def split : Second.Split 6 := ⟨0,2,5,3,2,1,rfl,rfl,rfl⟩
def frame : Frame := ⟨(11,20),.north⟩
def schedule := 0x1000001002000000001002003004000000001002000001000001000001002000000001002003000001002003004005006000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006

theorem valid : Carrier.Law rule 73 schedule :=
  Lift.checked (k:=72) (rs:=[6, 14, 22, 30, 38, 45, 49, 50, 53, 55, 57, 60, 61, 66, 67, 70, 72]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 6 rule :=
  Lift.compatible (k:=72) (rs:=[6, 14, 22, 30, 38, 45, 49, 50, 53, 55, 57, 60, 61, 66, 67, 70, 72]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 73 schedule 2783 (start 19) gridSmall73x19983 := runSmall73x19983

theorem grid : Lift.gate 73 13 19 frame split 20437
    (Carrier.stop 73 schedule gridSmall73x19983) = true := by decide +kernel

theorem entered : Lift.Entry rule 20437 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 20437 (Lift.period 6) = turns split :=
  Lift.order (m:=6) (d:=split) (F:=frame) (w:=rule) (T:=20437) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (20437+i)) 572 (2,2) :=
  Lift.carried (m:=6) (d:=split) (F:=frame) (w:=rule) (T:=20437) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 20437 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small73x19983
