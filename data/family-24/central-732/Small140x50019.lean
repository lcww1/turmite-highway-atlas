import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall140x50019 140 0x1002000001000000001002003004005006000001000000001002000001002003000001000001002003004005006007000001002003004005006007008009000001002003004005006007008000000001000000001002000001000000001000000001002003004000000000001000001002000001000000000000001002003004005006007008000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008 29 "" 16384 7251
#last_grid gridSmall140x50019 runSmall140x50019

namespace Small140x50019
def rule := Lift.literal 139 [8, 18, 28, 38, 48, 57, 58, 59, 60, 62, 65, 67, 68, 69, 74, 75, 77, 78, 80, 83, 84, 86, 87, 96, 106, 114, 116, 120, 123, 124, 126, 133, 134, 136, 139]
def split : Second.Split 8 := ⟨2,5,5,3,1,3,rfl,rfl,rfl⟩
def frame : Frame := ⟨(10,-26),.east⟩
def schedule := 0x1002000001000000001002003004005006000001000000001002000001002003000001000001002003004005006007000001002003004005006007008009000001002003004005006007008000000001000000001002000001000000001000000001002003004000000000001000001002000001000000000000001002003004005006007008000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008

theorem valid : Carrier.Law rule 140 schedule :=
  Lift.checked (k:=139) (rs:=[8, 18, 28, 38, 48, 57, 58, 59, 60, 62, 65, 67, 68, 69, 74, 75, 77, 78, 80, 83, 84, 86, 87, 96, 106, 114, 116, 120, 123, 124, 126, 133, 134, 136, 139]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 8 rule :=
  Lift.compatible (k:=139) (rs:=[8, 18, 28, 38, 48, 57, 58, 59, 60, 62, 65, 67, 68, 69, 74, 75, 77, 78, 80, 83, 84, 86, 87, 96, 106, 114, 116, 120, 123, 124, 126, 133, 134, 136, 139]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 140 schedule 7251 (start 29) gridSmall140x50019 := runSmall140x50019

theorem grid : Lift.gate 140 21 29 frame split 50560
    (Carrier.stop 140 schedule gridSmall140x50019) = true := by decide +kernel

theorem entered : Lift.Entry rule 50560 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 50560 (Lift.period 8) = turns split :=
  Lift.order (m:=8) (d:=split) (F:=frame) (w:=rule) (T:=50560) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (50560+i)) 732 (2,-2) :=
  Lift.carried (m:=8) (d:=split) (F:=frame) (w:=rule) (T:=50560) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 50560 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small140x50019
