import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall88x22337 88 0x9000000001002000001000001002003000001002003004005000000001002000000000000001000000000000000001002003004005006007008000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008 15 "" 16384 3079
#last_grid gridSmall88x22337 runSmall88x22337

namespace Small88x22337
def rule := Lift.literal 87 [8, 18, 28, 38, 48, 57, 58, 59, 60, 61, 63, 64, 65, 66, 69, 70, 76, 80, 82, 85, 86]
def split : Second.Split 8 := ⟨5,2,7,0,4,1,rfl,rfl,rfl⟩
def frame : Frame := ⟨(18,-6),.east⟩
def schedule := 0x9000000001002000001000001002003000001002003004005000000001002000000000000001000000000000000001002003004005006007008000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008

theorem valid : Carrier.Law rule 88 schedule :=
  Lift.checked (k:=87) (rs:=[8, 18, 28, 38, 48, 57, 58, 59, 60, 61, 63, 64, 65, 66, 69, 70, 76, 80, 82, 85, 86]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 8 rule :=
  Lift.compatible (k:=87) (rs:=[8, 18, 28, 38, 48, 57, 58, 59, 60, 61, 63, 64, 65, 66, 69, 70, 76, 80, 82, 85, 86]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 88 schedule 3079 (start 15) gridSmall88x22337 := runSmall88x22337

theorem grid : Lift.gate 88 21 15 frame split 22572
    (Carrier.stop 88 schedule gridSmall88x22337) = true := by decide +kernel

theorem entered : Lift.Entry rule 22572 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 22572 (Lift.period 8) = turns split :=
  Lift.order (m:=8) (d:=split) (F:=frame) (w:=rule) (T:=22572) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (22572+i)) 732 (2,-2) :=
  Lift.carried (m:=8) (d:=split) (F:=frame) (w:=rule) (T:=22572) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 22572 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small88x22337
