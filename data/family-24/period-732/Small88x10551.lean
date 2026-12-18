import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall88x10551 88 0x9000000000000000000001000000000001002000000000001002003000001002000000001000000001000000000001002003004005006007008000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008 11 "" 16384 1271
#last_grid gridSmall88x10551 runSmall88x10551

namespace Small88x10551
def rule := Lift.literal 87 [8, 18, 28, 38, 48, 57, 58, 59, 61, 62, 64, 65, 68, 72, 73, 74, 77, 78, 79, 81, 82, 83, 84, 85, 86]
def split : Second.Split 8 := ⟨4,4,8,1,2,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(0,-17),.south⟩
def schedule := 0x9000000000000000000001000000000001002000000000001002003000001002000000001000000001000000000001002003004005006007008000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008

theorem valid : Carrier.Law rule 88 schedule :=
  Lift.checked (k:=87) (rs:=[8, 18, 28, 38, 48, 57, 58, 59, 61, 62, 64, 65, 68, 72, 73, 74, 77, 78, 79, 81, 82, 83, 84, 85, 86]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 8 rule :=
  Lift.compatible (k:=87) (rs:=[8, 18, 28, 38, 48, 57, 58, 59, 61, 62, 64, 65, 68, 72, 73, 74, 77, 78, 79, 81, 82, 83, 84, 85, 86]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 88 schedule 1271 (start 11) gridSmall88x10551 := runSmall88x10551

theorem grid : Lift.gate 88 13 11 frame split 11079
    (Carrier.stop 88 schedule gridSmall88x10551) = true := by decide +kernel

theorem entered : Lift.Entry rule 11079 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 11079 (Lift.period 8) = turns split :=
  Lift.order (m:=8) (d:=split) (F:=frame) (w:=rule) (T:=11079) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (11079+i)) 732 (-2,-2) :=
  Lift.carried (m:=8) (d:=split) (F:=frame) (w:=rule) (T:=11079) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 11079 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small88x10551
