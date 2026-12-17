import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall72x32108 72 0x7008000001002003000000001000001002003000000000001002000000000000001000001002000001002003004005006000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006 20 "" 16384 4721
#last_grid gridSmall72x32108 runSmall72x32108

namespace Small72x32108
def rule := Lift.literal 71 [6, 14, 22, 30, 38, 45, 48, 50, 51, 52, 53, 56, 57, 58, 62, 64, 65, 69]
def split : Second.Split 6 := ⟨2,3,6,1,1,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(25,20),.north⟩
def schedule := 0x7008000001002003000000001000001002003000000000001002000000000000001000001002000001002003004005006000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006

theorem valid : Carrier.Law rule 72 schedule :=
  Lift.checked (k:=71) (rs:=[6, 14, 22, 30, 38, 45, 48, 50, 51, 52, 53, 56, 57, 58, 62, 64, 65, 69]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 6 rule :=
  Lift.compatible (k:=71) (rs:=[6, 14, 22, 30, 38, 45, 48, 50, 51, 52, 53, 56, 57, 58, 62, 64, 65, 69]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 72 schedule 4721 (start 20) gridSmall72x32108 := runSmall72x32108

theorem grid : Lift.gate 72 15 20 frame split 32529
    (Carrier.stop 72 schedule gridSmall72x32108) = true := by decide +kernel

theorem entered : Lift.Entry rule 32529 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 32529 (Lift.period 6) = turns split :=
  Lift.order (m:=6) (d:=split) (F:=frame) (w:=rule) (T:=32529) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (32529+i)) 572 (2,2) :=
  Lift.carried (m:=6) (d:=split) (F:=frame) (w:=rule) (T:=32529) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 32529 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small72x32108
