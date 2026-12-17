import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall53x198296 53 0x5000001000001000000001000001000001002003000001000001000000001002003004000001002003004005000001002003004005000001002003004005000001002003004005000001002003004 37 "" 16384 45864
#last_grid gridSmall53x198296 runSmall53x198296

namespace Small53x198296
def rule := Lift.literal 52 [4, 10, 16, 22, 28, 33, 34, 36, 38, 42, 44, 46, 47, 49, 51]
def split : Second.Split 4 := ⟨1,0,4,0,2,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-31,-32),.south⟩
def schedule := 0x5000001000001000000001000001000001002003000001000001000000001002003004000001002003004005000001002003004005000001002003004005000001002003004005000001002003004

theorem valid : Carrier.Law rule 53 schedule :=
  Lift.checked (k:=52) (rs:=[4, 10, 16, 22, 28, 33, 34, 36, 38, 42, 44, 46, 47, 49, 51]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 4 rule :=
  Lift.compatible (k:=52) (rs:=[4, 10, 16, 22, 28, 33, 34, 36, 38, 42, 44, 46, 47, 49, 51]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 53 schedule 45864 (start 37) gridSmall53x198296 := runSmall53x198296

theorem grid : Lift.gate 53 23 37 frame split 198609
    (Carrier.stop 53 schedule gridSmall53x198296) = true := by decide +kernel

theorem entered : Lift.Entry rule 198609 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 198609 (Lift.period 4) = turns split :=
  Lift.order (m:=4) (d:=split) (F:=frame) (w:=rule) (T:=198609) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (198609+i)) 412 (-2,-2) :=
  Lift.carried (m:=4) (d:=split) (F:=frame) (w:=rule) (T:=198609) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 198609 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small53x198296
