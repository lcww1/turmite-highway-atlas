import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall64x120240 64 0x1000000001002003000000001000000001002000000000001000000000000001002003004005000001002003004005006000001002003004005006000001002003004005006000001002003004005006000001002003004005 35 "" 16384 28960
#last_grid gridSmall64x120240 runSmall64x120240

namespace Small64x120240
def rule := Lift.literal 63 [5, 12, 19, 26, 33, 39, 40, 41, 42, 44, 45, 46, 49, 50, 52, 53, 57, 58, 60, 61, 62, 63]
def split : Second.Split 5 := ⟨1,1,2,1,2,3,rfl,rfl,rfl⟩
def frame : Frame := ⟨(30,19),.north⟩
def schedule := 0x1000000001002003000000001000000001002000000000001000000000000001002003004005000001002003004005006000001002003004005006000001002003004005006000001002003004005006000001002003004005

theorem valid : Carrier.Law rule 64 schedule :=
  Lift.checked (k:=63) (rs:=[5, 12, 19, 26, 33, 39, 40, 41, 42, 44, 45, 46, 49, 50, 52, 53, 57, 58, 60, 61, 62, 63]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 5 rule :=
  Lift.compatible (k:=63) (rs:=[5, 12, 19, 26, 33, 39, 40, 41, 42, 44, 45, 46, 49, 50, 52, 53, 57, 58, 60, 61, 62, 63]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 64 schedule 28960 (start 35) gridSmall64x120240 := runSmall64x120240

theorem grid : Lift.gate 64 22 35 frame split 120367
    (Carrier.stop 64 schedule gridSmall64x120240) = true := by decide +kernel

theorem entered : Lift.Entry rule 120367 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 120367 (Lift.period 5) = turns split :=
  Lift.order (m:=5) (d:=split) (F:=frame) (w:=rule) (T:=120367) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (120367+i)) 492 (2,2) :=
  Lift.carried (m:=5) (d:=split) (F:=frame) (w:=rule) (T:=120367) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 120367 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small64x120240
