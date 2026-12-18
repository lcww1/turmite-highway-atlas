import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall105x16312 105 0x1002003004005000001000001002003004005006007008000001002000001002000000001002003000001002000001000001002000001002003004005000000000001000000001002003004005006007008000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008 15 "" 16384 2134
#last_grid gridSmall105x16312 runSmall105x16312

namespace Small105x16312
def rule := Lift.literal 104 [8, 18, 28, 38, 48, 57, 58, 60, 61, 62, 68, 71, 73, 76, 80, 81, 84, 87, 96, 98, 104]
def split : Second.Split 8 := ⟨3,3,5,2,3,3,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-1,-18),.south⟩
def schedule := 0x1002003004005000001000001002003004005006007008000001002000001002000000001002003000001002000001000001002000001002003004005000000000001000000001002003004005006007008000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008

theorem valid : Carrier.Law rule 105 schedule :=
  Lift.checked (k:=104) (rs:=[8, 18, 28, 38, 48, 57, 58, 60, 61, 62, 68, 71, 73, 76, 80, 81, 84, 87, 96, 98, 104]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 8 rule :=
  Lift.compatible (k:=104) (rs:=[8, 18, 28, 38, 48, 57, 58, 60, 61, 62, 68, 71, 73, 76, 80, 81, 84, 87, 96, 98, 104]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 105 schedule 2134 (start 15) gridSmall105x16312 := runSmall105x16312

theorem grid : Lift.gate 105 14 15 frame split 16857
    (Carrier.stop 105 schedule gridSmall105x16312) = true := by decide +kernel

theorem entered : Lift.Entry rule 16857 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 16857 (Lift.period 8) = turns split :=
  Lift.order (m:=8) (d:=split) (F:=frame) (w:=rule) (T:=16857) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (16857+i)) 732 (-2,-2) :=
  Lift.carried (m:=8) (d:=split) (F:=frame) (w:=rule) (T:=16857) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 16857 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small105x16312
