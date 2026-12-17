import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall82x47323 82 0x800900a00b000000001002000000000001000000000000001000000001002000001002003004005006007008000001002003004005006007000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007 26 "" 16384 6307
#last_grid gridSmall82x47323 runSmall82x47323

namespace Small82x47323
def rule := Lift.literal 81 [7, 16, 25, 34, 43, 51, 60, 63, 64, 66, 67, 68, 69, 71, 72, 73, 76, 77]
def split : Second.Split 7 := ⟨0,4,5,4,1,2,rfl,rfl,rfl⟩
def frame : Frame := ⟨(5,22),.north⟩
def schedule := 0x800900a00b000000001002000000000001000000000000001000000001002000001002003004005006007008000001002003004005006007000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007

theorem valid : Carrier.Law rule 82 schedule :=
  Lift.checked (k:=81) (rs:=[7, 16, 25, 34, 43, 51, 60, 63, 64, 66, 67, 68, 69, 71, 72, 73, 76, 77]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 7 rule :=
  Lift.compatible (k:=81) (rs:=[7, 16, 25, 34, 43, 51, 60, 63, 64, 66, 67, 68, 69, 71, 72, 73, 76, 77]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 82 schedule 6307 (start 26) gridSmall82x47323 := runSmall82x47323

theorem grid : Lift.gate 82 13 26 frame split 47817
    (Carrier.stop 82 schedule gridSmall82x47323) = true := by decide +kernel

theorem entered : Lift.Entry rule 47817 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 47817 (Lift.period 7) = turns split :=
  Lift.order (m:=7) (d:=split) (F:=frame) (w:=rule) (T:=47817) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (47817+i)) 652 (2,2) :=
  Lift.carried (m:=7) (d:=split) (F:=frame) (w:=rule) (T:=47817) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 47817 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small82x47323
