import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall62x12797 62 0x6000001000000000000000000000001002000000000000000000001000001002000001002003004005000001002003004005006000001002003004005006000001002003004005006000001002003004005006000001002003004005 18 "" 16384 2260
#last_grid gridSmall62x12797 runSmall62x12797

namespace Small62x12797
def rule := Lift.literal 61 [5, 12, 19, 26, 33, 39, 42, 44, 45, 46, 47, 48, 49, 52, 53, 54, 55, 56, 57, 58, 60]
def split : Second.Split 5 := ⟨2,2,5,0,1,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(11,-15),.east⟩
def schedule := 0x6000001000000000000000000000001002000000000000000000001000001002000001002003004005000001002003004005006000001002003004005006000001002003004005006000001002003004005006000001002003004005

theorem valid : Carrier.Law rule 62 schedule :=
  Lift.checked (k:=61) (rs:=[5, 12, 19, 26, 33, 39, 42, 44, 45, 46, 47, 48, 49, 52, 53, 54, 55, 56, 57, 58, 60]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 5 rule :=
  Lift.compatible (k:=61) (rs:=[5, 12, 19, 26, 33, 39, 42, 44, 45, 46, 47, 48, 49, 52, 53, 54, 55, 56, 57, 58, 60]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 62 schedule 2260 (start 18) gridSmall62x12797 := runSmall62x12797

theorem grid : Lift.gate 62 14 18 frame split 13178
    (Carrier.stop 62 schedule gridSmall62x12797) = true := by decide +kernel

theorem entered : Lift.Entry rule 13178 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 13178 (Lift.period 5) = turns split :=
  Lift.order (m:=5) (d:=split) (F:=frame) (w:=rule) (T:=13178) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (13178+i)) 492 (2,-2) :=
  Lift.carried (m:=5) (d:=split) (F:=frame) (w:=rule) (T:=13178) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 13178 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small62x12797
