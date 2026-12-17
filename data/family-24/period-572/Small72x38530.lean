import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall72x38530 72 0x700800900a00b00c000001002003000001000000001000001000000001000000001002003004000001002003004005006000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006 31 "" 16384 5744
#last_grid gridSmall72x38530 runSmall72x38530

namespace Small72x38530
def rule := Lift.literal 71 [6, 14, 22, 30, 38, 45, 50, 51, 53, 54, 56, 58, 59, 61, 65]
def split : Second.Split 6 := ⟨3,0,6,0,4,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-24,24),.west⟩
def schedule := 0x700800900a00b00c000001002003000001000000001000001000000001000000001002003004000001002003004005006000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006

theorem valid : Carrier.Law rule 72 schedule :=
  Lift.checked (k:=71) (rs:=[6, 14, 22, 30, 38, 45, 50, 51, 53, 54, 56, 58, 59, 61, 65]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 6 rule :=
  Lift.compatible (k:=71) (rs:=[6, 14, 22, 30, 38, 45, 50, 51, 53, 54, 56, 58, 59, 61, 65]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 72 schedule 5744 (start 31) gridSmall72x38530 := runSmall72x38530

theorem grid : Lift.gate 72 19 31 frame split 39236
    (Carrier.stop 72 schedule gridSmall72x38530) = true := by decide +kernel

theorem entered : Lift.Entry rule 39236 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 39236 (Lift.period 6) = turns split :=
  Lift.order (m:=6) (d:=split) (F:=frame) (w:=rule) (T:=39236) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (39236+i)) 572 (-2,2) :=
  Lift.carried (m:=6) (d:=split) (F:=frame) (w:=rule) (T:=39236) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 39236 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small72x38530
