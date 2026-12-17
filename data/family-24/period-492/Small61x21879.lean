import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall61x21879 61 0x6007000000000000000001002000000000000000001000001002003000000000001002003004005000001002003004005006000001002003004005006000001002003004005006000001002003004005006000001002003004005 17 "" 16384 3940
#last_grid gridSmall61x21879 runSmall61x21879

namespace Small61x21879
def rule := Lift.literal 60 [5, 12, 19, 26, 33, 39, 40, 41, 45, 47, 48, 49, 50, 51, 54, 55, 56, 57, 58]
def split : Second.Split 5 := ⟨2,3,2,0,0,3,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-12,20),.west⟩
def schedule := 0x6007000000000000000001002000000000000000001000001002003000000000001002003004005000001002003004005006000001002003004005006000001002003004005006000001002003004005006000001002003004005

theorem valid : Carrier.Law rule 61 schedule :=
  Lift.checked (k:=60) (rs:=[5, 12, 19, 26, 33, 39, 40, 41, 45, 47, 48, 49, 50, 51, 54, 55, 56, 57, 58]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 5 rule :=
  Lift.compatible (k:=60) (rs:=[5, 12, 19, 26, 33, 39, 40, 41, 45, 47, 48, 49, 50, 51, 54, 55, 56, 57, 58]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 61 schedule 3940 (start 17) gridSmall61x21879 := runSmall61x21879

theorem grid : Lift.gate 61 15 17 frame split 22228
    (Carrier.stop 61 schedule gridSmall61x21879) = true := by decide +kernel

theorem entered : Lift.Entry rule 22228 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 22228 (Lift.period 5) = turns split :=
  Lift.order (m:=5) (d:=split) (F:=frame) (w:=rule) (T:=22228) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (22228+i)) 492 (-2,2) :=
  Lift.carried (m:=5) (d:=split) (F:=frame) (w:=rule) (T:=22228) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 22228 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small61x21879
