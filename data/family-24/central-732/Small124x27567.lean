import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall124x27567 124 0x1002003000001002000001002000001002003004005006000001002003004005006007008009000001002003004005006007008000000001000000001002000001000000001000000001002003004000000000001000001002000001000000000000001002003004005006007008000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008 20 "" 16384 3663
#last_grid gridSmall124x27567 runSmall124x27567

namespace Small124x27567
def rule := Lift.literal 123 [8, 18, 28, 38, 48, 57, 58, 59, 60, 62, 65, 67, 68, 69, 74, 75, 77, 78, 80, 83, 84, 86, 87, 96, 106, 113, 116, 119, 123]
def split : Second.Split 8 := ⟨0,6,5,5,0,3,rfl,rfl,rfl⟩
def frame : Frame := ⟨(10,-26),.east⟩
def schedule := 0x1002003000001002000001002000001002003004005006000001002003004005006007008009000001002003004005006007008000000001000000001002000001000000001000000001002003004000000000001000001002000001000000000000001002003004005006007008000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008

theorem valid : Carrier.Law rule 124 schedule :=
  Lift.checked (k:=123) (rs:=[8, 18, 28, 38, 48, 57, 58, 59, 60, 62, 65, 67, 68, 69, 74, 75, 77, 78, 80, 83, 84, 86, 87, 96, 106, 113, 116, 119, 123]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 8 rule :=
  Lift.compatible (k:=123) (rs:=[8, 18, 28, 38, 48, 57, 58, 59, 60, 62, 65, 67, 68, 69, 74, 75, 77, 78, 80, 83, 84, 86, 87, 96, 106, 113, 116, 119, 123]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 124 schedule 3663 (start 20) gridSmall124x27567 := runSmall124x27567

theorem grid : Lift.gate 124 15 20 frame split 28204
    (Carrier.stop 124 schedule gridSmall124x27567) = true := by decide +kernel

theorem entered : Lift.Entry rule 28204 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 28204 (Lift.period 8) = turns split :=
  Lift.order (m:=8) (d:=split) (F:=frame) (w:=rule) (T:=28204) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (28204+i)) 732 (2,-2) :=
  Lift.carried (m:=8) (d:=split) (F:=frame) (w:=rule) (T:=28204) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 28204 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small124x27567
