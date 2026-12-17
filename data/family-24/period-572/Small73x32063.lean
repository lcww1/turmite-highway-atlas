import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall73x32063 73 0x1002003004005006000001002003000001002000001000000001002003000001000000001000001002003004005006000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006 17 "" 16384 4919
#last_grid gridSmall73x32063 runSmall73x32063

namespace Small73x32063
def rule := Lift.literal 72 [6, 14, 22, 30, 38, 45, 47, 48, 50, 54, 55, 57, 60, 64, 71, 72]
def split : Second.Split 6 := ⟨0,1,0,3,3,6,rfl,rfl,rfl⟩
def frame : Frame := ⟨(18,-16),.east⟩
def schedule := 0x1002003004005006000001002003000001002000001000000001002003000001000000001000001002003004005006000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006

theorem valid : Carrier.Law rule 73 schedule :=
  Lift.checked (k:=72) (rs:=[6, 14, 22, 30, 38, 45, 47, 48, 50, 54, 55, 57, 60, 64, 71, 72]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 6 rule :=
  Lift.compatible (k:=72) (rs:=[6, 14, 22, 30, 38, 45, 47, 48, 50, 54, 55, 57, 60, 64, 71, 72]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 73 schedule 4919 (start 17) gridSmall73x32063 := runSmall73x32063

theorem grid : Lift.gate 73 15 17 frame split 32556
    (Carrier.stop 73 schedule gridSmall73x32063) = true := by decide +kernel

theorem entered : Lift.Entry rule 32556 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 32556 (Lift.period 6) = turns split :=
  Lift.order (m:=6) (d:=split) (F:=frame) (w:=rule) (T:=32556) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (32556+i)) 572 (2,-2) :=
  Lift.carried (m:=6) (d:=split) (F:=frame) (w:=rule) (T:=32556) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 32556 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small73x32063
