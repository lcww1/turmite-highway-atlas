import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall55x200766 55 0x1002003000001002003000000001000001000000001002003004000001000001002003004000001002003004005000001002003004005000001002003004005000001002003004005000001002003004 40 "" 16384 43350
#last_grid gridSmall55x200766 runSmall55x200766

namespace Small55x200766
def rule := Lift.literal 54 [4, 10, 16, 22, 28, 33, 35, 40, 41, 43, 45, 46, 50, 54]
def split : Second.Split 4 := ⟨0,0,3,1,2,1,rfl,rfl,rfl⟩
def frame : Frame := ⟨(38,37),.north⟩
def schedule := 0x1002003000001002003000000001000001000000001002003004000001000001002003004000001002003004005000001002003004005000001002003004005000001002003004005000001002003004

theorem valid : Carrier.Law rule 55 schedule :=
  Lift.checked (k:=54) (rs:=[4, 10, 16, 22, 28, 33, 35, 40, 41, 43, 45, 46, 50, 54]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 4 rule :=
  Lift.compatible (k:=54) (rs:=[4, 10, 16, 22, 28, 33, 35, 40, 41, 43, 45, 46, 50, 54]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 55 schedule 43350 (start 40) gridSmall55x200766 := runSmall55x200766

theorem grid : Lift.gate 55 29 40 frame split 201091
    (Carrier.stop 55 schedule gridSmall55x200766) = true := by decide +kernel

theorem entered : Lift.Entry rule 201091 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 201091 (Lift.period 4) = turns split :=
  Lift.order (m:=4) (d:=split) (F:=frame) (w:=rule) (T:=201091) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (201091+i)) 412 (2,2) :=
  Lift.carried (m:=4) (d:=split) (F:=frame) (w:=rule) (T:=201091) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 201091 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small55x200766
