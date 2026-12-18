import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall88x15305 88 0x9000000000000000000001002000000000000000001002003004005006007000001000001002003000001000000001002003004005006007008000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008 12 "" 16384 1572
#last_grid gridSmall88x15305 runSmall88x15305

namespace Small88x15305
def rule := Lift.literal 87 [8, 18, 28, 38, 48, 57, 58, 60, 64, 66, 74, 75, 76, 77, 78, 81, 82, 83, 84, 85, 86]
def split : Second.Split 8 := ⟨4,3,0,1,3,8,rfl,rfl,rfl⟩
def frame : Frame := ⟨(19,-7),.east⟩
def schedule := 0x9000000000000000000001002000000000000000001002003004005006007000001000001002003000001000000001002003004005006007008000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008

theorem valid : Carrier.Law rule 88 schedule :=
  Lift.checked (k:=87) (rs:=[8, 18, 28, 38, 48, 57, 58, 60, 64, 66, 74, 75, 76, 77, 78, 81, 82, 83, 84, 85, 86]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 8 rule :=
  Lift.compatible (k:=87) (rs:=[8, 18, 28, 38, 48, 57, 58, 60, 64, 66, 74, 75, 76, 77, 78, 81, 82, 83, 84, 85, 86]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 88 schedule 1572 (start 12) gridSmall88x15305 := runSmall88x15305

theorem grid : Lift.gate 88 20 12 frame split 15846
    (Carrier.stop 88 schedule gridSmall88x15305) = true := by decide +kernel

theorem entered : Lift.Entry rule 15846 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 15846 (Lift.period 8) = turns split :=
  Lift.order (m:=8) (d:=split) (F:=frame) (w:=rule) (T:=15846) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (15846+i)) 732 (2,-2) :=
  Lift.carried (m:=8) (d:=split) (F:=frame) (w:=rule) (T:=15846) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 15846 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small88x15305
