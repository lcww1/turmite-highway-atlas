import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall55x277278 55 0x1002000001000000001000000000000001002000001000001000001002003004000001002003004005000001002003004005000001002003004005000001002003004005000001002003004 53 "" 16384 76904
#last_grid gridSmall55x277278 runSmall55x277278

namespace Small55x277278
def rule := Lift.literal 54 [4, 10, 16, 22, 28, 33, 35, 37, 40, 41, 42, 43, 45, 46, 48, 51, 52, 53, 54]
def split : Second.Split 4 := ⟨1,1,1,0,1,3,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-25,-38),.south⟩
def schedule := 0x1002000001000000001000000000000001002000001000001000001002003004000001002003004005000001002003004005000001002003004005000001002003004005000001002003004

theorem valid : Carrier.Law rule 55 schedule :=
  Lift.checked (k:=54) (rs:=[4, 10, 16, 22, 28, 33, 35, 37, 40, 41, 42, 43, 45, 46, 48, 51, 52, 53, 54]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 4 rule :=
  Lift.compatible (k:=54) (rs:=[4, 10, 16, 22, 28, 33, 35, 37, 40, 41, 42, 43, 45, 46, 48, 51, 52, 53, 54]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 55 schedule 76904 (start 53) gridSmall55x277278 := runSmall55x277278

theorem grid : Lift.gate 55 14 53 frame split 277425
    (Carrier.stop 55 schedule gridSmall55x277278) = true := by decide +kernel

theorem entered : Lift.Entry rule 277425 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 277425 (Lift.period 4) = turns split :=
  Lift.order (m:=4) (d:=split) (F:=frame) (w:=rule) (T:=277425) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (277425+i)) 412 (-2,-2) :=
  Lift.carried (m:=4) (d:=split) (F:=frame) (w:=rule) (T:=277425) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 277425 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small55x277278
