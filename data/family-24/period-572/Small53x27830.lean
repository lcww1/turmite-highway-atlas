import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall53x27830 53 0x5000000000001000000001002003004005000000001002003000000000001002003004000001002003004005000001002003004005000001002003004005000001002003004005000001002003004 24 "" 16384 5245
#last_grid gridSmall53x27830 runSmall53x27830

namespace Small53x27830
def rule := Lift.literal 52 [4, 10, 16, 22, 28, 33, 34, 35, 39, 40, 46, 47, 49, 50, 51]
def split : Second.Split 4 := ⟨1,2,4,0,0,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-16,-13),.south⟩
def schedule := 0x5000000000001000000001002003004005000000001002003000000000001002003004000001002003004005000001002003004005000001002003004005000001002003004005000001002003004

theorem valid : Carrier.Law rule 53 schedule :=
  Lift.checked (k:=52) (rs:=[4, 10, 16, 22, 28, 33, 34, 35, 39, 40, 46, 47, 49, 50, 51]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 4 rule :=
  Lift.compatible (k:=52) (rs:=[4, 10, 16, 22, 28, 33, 34, 35, 39, 40, 46, 47, 49, 50, 51]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 53 schedule 5245 (start 24) gridSmall53x27830 := runSmall53x27830

theorem grid : Lift.gate 53 16 24 frame split 28127
    (Carrier.stop 53 schedule gridSmall53x27830) = true := by decide +kernel

theorem entered : Lift.Entry rule 28127 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 28127 (Lift.period 4) = turns split :=
  Lift.order (m:=4) (d:=split) (F:=frame) (w:=rule) (T:=28127) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (28127+i)) 412 (-2,-2) :=
  Lift.carried (m:=4) (d:=split) (F:=frame) (w:=rule) (T:=28127) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 28127 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small53x27830
