import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall53x2075473 53 0x5006007000001002003004005006000001000000001000001000001002003004005006000001002003004005000001002003004005000001002003004005000001002003004005000001002003004 106 "" 16384 411947
#last_grid gridSmall53x2075473 runSmall53x2075473

namespace Small53x2075473
def rule := Lift.literal 52 [4, 10, 16, 22, 28, 35, 37, 39, 40, 42, 49]
def split : Second.Split 4 := ⟨1,0,3,0,2,1,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-101,-17),.west⟩
def schedule := 0x5006007000001002003004005006000001000000001000001000001002003004005006000001002003004005000001002003004005000001002003004005000001002003004005000001002003004

theorem valid : Carrier.Law rule 53 schedule :=
  Lift.checked (k:=52) (rs:=[4, 10, 16, 22, 28, 35, 37, 39, 40, 42, 49]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 4 rule :=
  Lift.compatible (k:=52) (rs:=[4, 10, 16, 22, 28, 35, 37, 39, 40, 42, 49]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 53 schedule 411947 (start 106) gridSmall53x2075473 := runSmall53x2075473

theorem grid : Lift.gate 53 132 106 frame split 2075798
    (Carrier.stop 53 schedule gridSmall53x2075473) = true := by decide +kernel

theorem entered : Lift.Entry rule 2075798 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 2075798 (Lift.period 4) = turns split :=
  Lift.order (m:=4) (d:=split) (F:=frame) (w:=rule) (T:=2075798) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (2075798+i)) 412 (-2,2) :=
  Lift.carried (m:=4) (d:=split) (F:=frame) (w:=rule) (T:=2075798) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 2075798 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small53x2075473
