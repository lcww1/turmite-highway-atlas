import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall64x22223 64 0x6000000000001002003004000000000000001000000001000000000000000000000000000001002003004005000001002003004005006000001002003004005006000001002003004005006000001002003004005006000001002003004005 22 "" 16384 4871
#last_grid gridSmall64x22223 runSmall64x22223

namespace Small64x22223
def rule := Lift.literal 63 [5, 12, 19, 26, 33, 39, 40, 41, 42, 43, 44, 45, 46, 47, 49, 50, 52, 53, 54, 55, 60, 61, 62]
def split : Second.Split 5 := ⟨2,1,0,0,2,5,rfl,rfl,rfl⟩
def frame : Frame := ⟨(12,-16),.east⟩
def schedule := 0x6000000000001002003004000000000000001000000001000000000000000000000000000001002003004005000001002003004005006000001002003004005006000001002003004005006000001002003004005006000001002003004005

theorem valid : Carrier.Law rule 64 schedule :=
  Lift.checked (k:=63) (rs:=[5, 12, 19, 26, 33, 39, 40, 41, 42, 43, 44, 45, 46, 47, 49, 50, 52, 53, 54, 55, 60, 61, 62]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 5 rule :=
  Lift.compatible (k:=63) (rs:=[5, 12, 19, 26, 33, 39, 40, 41, 42, 43, 44, 45, 46, 47, 49, 50, 52, 53, 54, 55, 60, 61, 62]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 64 schedule 4871 (start 22) gridSmall64x22223 := runSmall64x22223

theorem grid : Lift.gate 64 15 22 frame split 22588
    (Carrier.stop 64 schedule gridSmall64x22223) = true := by decide +kernel

theorem entered : Lift.Entry rule 22588 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 22588 (Lift.period 5) = turns split :=
  Lift.order (m:=5) (d:=split) (F:=frame) (w:=rule) (T:=22588) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (22588+i)) 492 (2,-2) :=
  Lift.carried (m:=5) (d:=split) (F:=frame) (w:=rule) (T:=22588) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 22588 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small64x22223
