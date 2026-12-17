import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall72x10223 72 0x1000000000001000001002003000001000001000000000001002003004005000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006 18 "" 16384 1297
#last_grid gridSmall72x10223 runSmall72x10223

namespace Small72x10223
def rule := Lift.literal 71 [6, 14, 22, 30, 38, 46, 52, 53, 54, 56, 58, 62, 64, 65, 66, 68, 69, 70, 71]
def split : Second.Split 6 := ⟨0,3,1,3,1,5,rfl,rfl,rfl⟩
def frame : Frame := ⟨(8,-14),.east⟩
def schedule := 0x1000000000001000001002003000001000001000000000001002003004005000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006

theorem valid : Carrier.Law rule 72 schedule :=
  Lift.checked (k:=71) (rs:=[6, 14, 22, 30, 38, 46, 52, 53, 54, 56, 58, 62, 64, 65, 66, 68, 69, 70, 71]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 6 rule :=
  Lift.compatible (k:=71) (rs:=[6, 14, 22, 30, 38, 46, 52, 53, 54, 56, 58, 62, 64, 65, 66, 68, 69, 70, 71]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 72 schedule 1297 (start 18) gridSmall72x10223 := runSmall72x10223

theorem grid : Lift.gate 72 15 18 frame split 10716
    (Carrier.stop 72 schedule gridSmall72x10223) = true := by decide +kernel

theorem entered : Lift.Entry rule 10716 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 10716 (Lift.period 6) = turns split :=
  Lift.order (m:=6) (d:=split) (F:=frame) (w:=rule) (T:=10716) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (10716+i)) 572 (2,-2) :=
  Lift.carried (m:=6) (d:=split) (F:=frame) (w:=rule) (T:=10716) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 10716 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small72x10223
