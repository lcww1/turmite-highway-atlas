import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall88x32142 88 0x1002000001000001000000000001000001000001000001000000001002003004000001002003000001002000001002003004005006007008000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008 17 "" 16384 3936
#last_grid gridSmall88x32142 runSmall88x32142

namespace Small88x32142
def rule := Lift.literal 87 [8, 18, 28, 38, 48, 57, 60, 64, 69, 70, 72, 74, 76, 78, 79, 80, 82, 84, 87]
def split : Second.Split 8 := ⟨4,6,6,1,0,2,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-5,-10),.south⟩
def schedule := 0x1002000001000001000000000001000001000001000001000000001002003004000001002003000001002000001002003004005006007008000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008

theorem valid : Carrier.Law rule 88 schedule :=
  Lift.checked (k:=87) (rs:=[8, 18, 28, 38, 48, 57, 60, 64, 69, 70, 72, 74, 76, 78, 79, 80, 82, 84, 87]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 8 rule :=
  Lift.compatible (k:=87) (rs:=[8, 18, 28, 38, 48, 57, 60, 64, 69, 70, 72, 74, 76, 78, 79, 80, 82, 84, 87]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 88 schedule 3936 (start 17) gridSmall88x32142 := runSmall88x32142

theorem grid : Lift.gate 88 20 17 frame split 32309
    (Carrier.stop 88 schedule gridSmall88x32142) = true := by decide +kernel

theorem entered : Lift.Entry rule 32309 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 32309 (Lift.period 8) = turns split :=
  Lift.order (m:=8) (d:=split) (F:=frame) (w:=rule) (T:=32309) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (32309+i)) 732 (-2,-2) :=
  Lift.carried (m:=8) (d:=split) (F:=frame) (w:=rule) (T:=32309) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 32309 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small88x32142
