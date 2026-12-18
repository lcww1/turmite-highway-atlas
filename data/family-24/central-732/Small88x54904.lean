import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall88x54904 88 0x900a00b00000000100200300000100200000100000100000000000000100200300000100200300400500000100200300400500600700800900a000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008 38 "" 16384 6847
#last_grid gridSmall88x54904 runSmall88x54904

namespace Small88x54904
def rule := Lift.literal 87 [8, 18, 28, 38, 48, 59, 65, 69, 70, 71, 72, 74, 76, 79, 83, 84]
def split : Second.Split 8 := ⟨3,6,5,2,0,3,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-33,7),.west⟩
def schedule := 0x900a00b00000000100200300000100200000100000100000000000000100200300000100200300400500000100200300400500600700800900a000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008

theorem valid : Carrier.Law rule 88 schedule :=
  Lift.checked (k:=87) (rs:=[8, 18, 28, 38, 48, 59, 65, 69, 70, 71, 72, 74, 76, 79, 83, 84]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 8 rule :=
  Lift.compatible (k:=87) (rs:=[8, 18, 28, 38, 48, 59, 65, 69, 70, 71, 72, 74, 76, 79, 83, 84]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 88 schedule 6847 (start 38) gridSmall88x54904 := runSmall88x54904

theorem grid : Lift.gate 88 26 38 frame split 55434
    (Carrier.stop 88 schedule gridSmall88x54904) = true := by decide +kernel

theorem entered : Lift.Entry rule 55434 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 55434 (Lift.period 8) = turns split :=
  Lift.order (m:=8) (d:=split) (F:=frame) (w:=rule) (T:=55434) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (55434+i)) 732 (-2,2) :=
  Lift.carried (m:=8) (d:=split) (F:=frame) (w:=rule) (T:=55434) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 55434 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small88x54904
