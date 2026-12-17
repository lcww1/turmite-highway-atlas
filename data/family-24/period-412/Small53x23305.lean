import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall53x23305 53 0x1002003004000000000000000001000000000000001002000001000001002003004000001002003004005000001002003004005000001002003004005000001002003004005000001002003004 23 "" 16384 4565
#last_grid gridSmall53x23305 runSmall53x23305

namespace Small53x23305
def rule := Lift.literal 52 [4, 10, 16, 22, 28, 33, 35, 38, 39, 40, 41, 43, 44, 45, 46, 47, 52]
def split : Second.Split 4 := ⟨0,1,0,1,1,4,rfl,rfl,rfl⟩
def frame : Frame := ⟨(20,8),.east⟩
def schedule := 0x1002003004000000000000000001000000000000001002000001000001002003004000001002003004005000001002003004005000001002003004005000001002003004005000001002003004

theorem valid : Carrier.Law rule 53 schedule :=
  Lift.checked (k:=52) (rs:=[4, 10, 16, 22, 28, 33, 35, 38, 39, 40, 41, 43, 44, 45, 46, 47, 52]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 4 rule :=
  Lift.compatible (k:=52) (rs:=[4, 10, 16, 22, 28, 33, 35, 38, 39, 40, 41, 43, 44, 45, 46, 47, 52]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 53 schedule 4565 (start 23) gridSmall53x23305 := runSmall53x23305

theorem grid : Lift.gate 53 33 23 frame split 23424
    (Carrier.stop 53 schedule gridSmall53x23305) = true := by decide +kernel

theorem entered : Lift.Entry rule 23424 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 23424 (Lift.period 4) = turns split :=
  Lift.order (m:=4) (d:=split) (F:=frame) (w:=rule) (T:=23424) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (23424+i)) 412 (2,-2) :=
  Lift.carried (m:=4) (d:=split) (F:=frame) (w:=rule) (T:=23424) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 23424 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small53x23305
