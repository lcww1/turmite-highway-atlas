import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall88x42923 88 0x900a000001000001002000001000001002003000000001002003004005000001000001000000001002003000000001002003004005006007008000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008 24 "" 16384 5163
#last_grid gridSmall88x42923 runSmall88x42923

namespace Small88x42923
def rule := Lift.literal 87 [8, 18, 28, 38, 48, 57, 58, 62, 63, 65, 67, 73, 74, 78, 80, 83, 85]
def split : Second.Split 8 := ⟨1,1,6,4,5,2,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-5,23),.west⟩
def schedule := 0x900a000001000001002000001000001002003000000001002003004005000001000001000000001002003000000001002003004005006007008000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008

theorem valid : Carrier.Law rule 88 schedule :=
  Lift.checked (k:=87) (rs:=[8, 18, 28, 38, 48, 57, 58, 62, 63, 65, 67, 73, 74, 78, 80, 83, 85]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 8 rule :=
  Lift.compatible (k:=87) (rs:=[8, 18, 28, 38, 48, 57, 58, 62, 63, 65, 67, 73, 74, 78, 80, 83, 85]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 88 schedule 5163 (start 24) gridSmall88x42923 := runSmall88x42923

theorem grid : Lift.gate 88 15 24 frame split 43090
    (Carrier.stop 88 schedule gridSmall88x42923) = true := by decide +kernel

theorem entered : Lift.Entry rule 43090 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 43090 (Lift.period 8) = turns split :=
  Lift.order (m:=8) (d:=split) (F:=frame) (w:=rule) (T:=43090) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (43090+i)) 732 (-2,2) :=
  Lift.carried (m:=8) (d:=split) (F:=frame) (w:=rule) (T:=43090) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 43090 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small88x42923
