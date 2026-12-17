import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall72x13386 72 0x7000001000000001000001000000001000001000000000001000001002003000001000000000000001002003004005006000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006 17 "" 16384 2068
#last_grid gridSmall72x13386 runSmall72x13386

namespace Small72x13386
def rule := Lift.literal 71 [6, 14, 22, 30, 38, 45, 46, 47, 48, 50, 54, 56, 57, 58, 60, 62, 63, 65, 67, 68, 70]
def split : Second.Split 6 := ⟨0,0,5,3,4,1,rfl,rfl,rfl⟩
def frame : Frame := ⟨(16,13),.north⟩
def schedule := 0x7000001000000001000001000000001000001000000000001000001002003000001000000000000001002003004005006000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006

theorem valid : Carrier.Law rule 72 schedule :=
  Lift.checked (k:=71) (rs:=[6, 14, 22, 30, 38, 45, 46, 47, 48, 50, 54, 56, 57, 58, 60, 62, 63, 65, 67, 68, 70]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 6 rule :=
  Lift.compatible (k:=71) (rs:=[6, 14, 22, 30, 38, 45, 46, 47, 48, 50, 54, 56, 57, 58, 60, 62, 63, 65, 67, 68, 70]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 72 schedule 2068 (start 17) gridSmall72x13386 := runSmall72x13386

theorem grid : Lift.gate 72 13 17 frame split 13879
    (Carrier.stop 72 schedule gridSmall72x13386) = true := by decide +kernel

theorem entered : Lift.Entry rule 13879 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 13879 (Lift.period 6) = turns split :=
  Lift.order (m:=6) (d:=split) (F:=frame) (w:=rule) (T:=13879) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (13879+i)) 572 (2,2) :=
  Lift.carried (m:=6) (d:=split) (F:=frame) (w:=rule) (T:=13879) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 13879 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small72x13386
