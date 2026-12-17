import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall73x40979 73 0x700800900a00b000000001002000001000000000001000001000000000000001002003004000000000001002003004005006000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006 18 "" 16384 5532
#last_grid gridSmall73x40979 runSmall73x40979

namespace Small73x40979
def rule := Lift.literal 72 [6, 14, 22, 30, 38, 45, 46, 47, 52, 53, 54, 55, 57, 59, 60, 61, 63, 66, 67]
def split : Second.Split 6 := ⟨3,2,4,0,2,2,rfl,rfl,rfl⟩
def frame : Frame := ⟨(39,1),.east⟩
def schedule := 0x700800900a00b000000001002000001000000000001000001000000000000001002003004000000000001002003004005006000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006

theorem valid : Carrier.Law rule 73 schedule :=
  Lift.checked (k:=72) (rs:=[6, 14, 22, 30, 38, 45, 46, 47, 52, 53, 54, 55, 57, 59, 60, 61, 63, 66, 67]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 6 rule :=
  Lift.compatible (k:=72) (rs:=[6, 14, 22, 30, 38, 45, 46, 47, 52, 53, 54, 55, 57, 59, 60, 61, 63, 66, 67]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 73 schedule 5532 (start 18) gridSmall73x40979 := runSmall73x40979

theorem grid : Lift.gate 73 35 18 frame split 41114
    (Carrier.stop 73 schedule gridSmall73x40979) = true := by decide +kernel

theorem entered : Lift.Entry rule 41114 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 41114 (Lift.period 6) = turns split :=
  Lift.order (m:=6) (d:=split) (F:=frame) (w:=rule) (T:=41114) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (41114+i)) 572 (2,-2) :=
  Lift.carried (m:=6) (d:=split) (F:=frame) (w:=rule) (T:=41114) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 41114 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small73x40979
