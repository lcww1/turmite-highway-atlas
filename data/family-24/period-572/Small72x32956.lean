import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall72x32956 72 0x1002003004000001002003004000000001000000001002000000000000000000000001000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006 23 "" 16384 5199
#last_grid gridSmall72x32956 runSmall72x32956

namespace Small72x32956
def rule := Lift.literal 71 [6, 14, 22, 30, 38, 46, 48, 49, 50, 51, 52, 53, 54, 57, 58, 60, 61, 66, 71]
def split : Second.Split 6 := ⟨0,3,5,3,1,1,rfl,rfl,rfl⟩
def frame : Frame := ⟨(21,20),.north⟩
def schedule := 0x1002003004000001002003004000000001000000001002000000000000000000000001000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006

theorem valid : Carrier.Law rule 72 schedule :=
  Lift.checked (k:=71) (rs:=[6, 14, 22, 30, 38, 46, 48, 49, 50, 51, 52, 53, 54, 57, 58, 60, 61, 66, 71]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 6 rule :=
  Lift.compatible (k:=71) (rs:=[6, 14, 22, 30, 38, 46, 48, 49, 50, 51, 52, 53, 54, 57, 58, 60, 61, 66, 71]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 72 schedule 5199 (start 23) gridSmall72x32956 := runSmall72x32956

theorem grid : Lift.gate 72 17 23 frame split 33449
    (Carrier.stop 72 schedule gridSmall72x32956) = true := by decide +kernel

theorem entered : Lift.Entry rule 33449 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 33449 (Lift.period 6) = turns split :=
  Lift.order (m:=6) (d:=split) (F:=frame) (w:=rule) (T:=33449) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (33449+i)) 572 (2,2) :=
  Lift.carried (m:=6) (d:=split) (F:=frame) (w:=rule) (T:=33449) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 33449 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small72x32956
