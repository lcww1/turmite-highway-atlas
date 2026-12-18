import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall88x40844 88 0x900a00000000100000100200300400000100000100000100200000000100200000100000100000000000100200300400500600700800900a00b000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008 27 "" 16384 5351
#last_grid gridSmall88x40844 runSmall88x40844

namespace Small88x40844
def rule := Lift.literal 87 [8, 18, 28, 38, 48, 60, 61, 62, 64, 66, 69, 70, 73, 75, 77, 82, 84, 85]
def split : Second.Split 8 := ⟨1,1,2,4,5,6,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-20,-5),.south⟩
def schedule := 0x900a00000000100000100200300400000100000100000100200000000100200000100000100000000000100200300400500600700800900a00b000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008

theorem valid : Carrier.Law rule 88 schedule :=
  Lift.checked (k:=87) (rs:=[8, 18, 28, 38, 48, 60, 61, 62, 64, 66, 69, 70, 73, 75, 77, 82, 84, 85]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 8 rule :=
  Lift.compatible (k:=87) (rs:=[8, 18, 28, 38, 48, 60, 61, 62, 64, 66, 69, 70, 73, 75, 77, 82, 84, 85]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 88 schedule 5351 (start 27) gridSmall88x40844 := runSmall88x40844

theorem grid : Lift.gate 88 19 27 frame split 41547
    (Carrier.stop 88 schedule gridSmall88x40844) = true := by decide +kernel

theorem entered : Lift.Entry rule 41547 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 41547 (Lift.period 8) = turns split :=
  Lift.order (m:=8) (d:=split) (F:=frame) (w:=rule) (T:=41547) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (41547+i)) 732 (-2,-2) :=
  Lift.carried (m:=8) (d:=split) (F:=frame) (w:=rule) (T:=41547) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 41547 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small88x40844
