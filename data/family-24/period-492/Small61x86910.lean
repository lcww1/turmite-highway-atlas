import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall61x86910 61 0x6000001002000001000000001000001002003004000001000001000000001002003004005006007000001002003004005006000001002003004005006000001002003004005006000001002003004005006000001002003004005 28 "" 16384 15342
#last_grid gridSmall61x86910 runSmall61x86910

namespace Small61x86910
def rule := Lift.literal 60 [5, 12, 19, 26, 33, 41, 42, 44, 46, 51, 53, 54, 56, 59]
def split : Second.Split 5 := ⟨1,0,5,1,3,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(34,7),.north⟩
def schedule := 0x6000001002000001000000001000001002003004000001000001000000001002003004005006007000001002003004005006000001002003004005006000001002003004005006000001002003004005006000001002003004005

theorem valid : Carrier.Law rule 61 schedule :=
  Lift.checked (k:=60) (rs:=[5, 12, 19, 26, 33, 41, 42, 44, 46, 51, 53, 54, 56, 59]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 5 rule :=
  Lift.compatible (k:=60) (rs:=[5, 12, 19, 26, 33, 41, 42, 44, 46, 51, 53, 54, 56, 59]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 61 schedule 15342 (start 28) gridSmall61x86910 := runSmall61x86910

theorem grid : Lift.gate 61 34 28 frame split 87307
    (Carrier.stop 61 schedule gridSmall61x86910) = true := by decide +kernel

theorem entered : Lift.Entry rule 87307 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 87307 (Lift.period 5) = turns split :=
  Lift.order (m:=5) (d:=split) (F:=frame) (w:=rule) (T:=87307) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (87307+i)) 492 (2,2) :=
  Lift.carried (m:=5) (d:=split) (F:=frame) (w:=rule) (T:=87307) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 87307 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small61x86910
