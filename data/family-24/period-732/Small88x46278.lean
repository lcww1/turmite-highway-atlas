import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall88x46278 88 0x900a00000000000000000000000100000000100200000100200300000100000000100000100200300000100200300400500600700800900a00b000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008 34 "" 16384 5594
#last_grid gridSmall88x46278 runSmall88x46278

namespace Small88x46278
def rule := Lift.literal 87 [8, 18, 28, 38, 48, 60, 64, 66, 67, 69, 73, 76, 77, 79, 80, 81, 82, 83, 84, 85]
def split : Second.Split 8 := ⟨2,5,3,3,1,5,rfl,rfl,rfl⟩
def frame : Frame := ⟨(2,31),.north⟩
def schedule := 0x900a00000000000000000000000100000000100200000100200300000100000000100000100200300000100200300400500600700800900a00b000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008

theorem valid : Carrier.Law rule 88 schedule :=
  Lift.checked (k:=87) (rs:=[8, 18, 28, 38, 48, 60, 64, 66, 67, 69, 73, 76, 77, 79, 80, 81, 82, 83, 84, 85]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 8 rule :=
  Lift.compatible (k:=87) (rs:=[8, 18, 28, 38, 48, 60, 64, 66, 67, 69, 73, 76, 77, 79, 80, 81, 82, 83, 84, 85]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 88 schedule 5594 (start 34) gridSmall88x46278 := runSmall88x46278

theorem grid : Lift.gate 88 13 34 frame split 46855
    (Carrier.stop 88 schedule gridSmall88x46278) = true := by decide +kernel

theorem entered : Lift.Entry rule 46855 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 46855 (Lift.period 8) = turns split :=
  Lift.order (m:=8) (d:=split) (F:=frame) (w:=rule) (T:=46855) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (46855+i)) 732 (2,2) :=
  Lift.carried (m:=8) (d:=split) (F:=frame) (w:=rule) (T:=46855) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 46855 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small88x46278
