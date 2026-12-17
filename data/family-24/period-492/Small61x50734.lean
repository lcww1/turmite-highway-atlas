import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall61x50734 61 0x1002003000000001000000001002003000001000000001000001002000001002003004005000001002003004005006000001002003004005006000001002003004005006000001002003004005006000001002003004005 20 "" 16384 8444
#last_grid gridSmall61x50734 runSmall61x50734

namespace Small61x50734
def rule := Lift.literal 60 [5, 12, 19, 26, 33, 39, 42, 44, 45, 47, 51, 52, 54, 55, 59, 60]
def split : Second.Split 5 := ⟨2,3,5,0,0,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(32,9),.north⟩
def schedule := 0x1002003000000001000000001002003000001000000001000001002000001002003004005000001002003004005006000001002003004005006000001002003004005006000001002003004005006000001002003004005

theorem valid : Carrier.Law rule 61 schedule :=
  Lift.checked (k:=60) (rs:=[5, 12, 19, 26, 33, 39, 42, 44, 45, 47, 51, 52, 54, 55, 59, 60]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 5 rule :=
  Lift.compatible (k:=60) (rs:=[5, 12, 19, 26, 33, 39, 42, 44, 45, 47, 51, 52, 54, 55, 59, 60]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 61 schedule 8444 (start 20) gridSmall61x50734 := runSmall61x50734

theorem grid : Lift.gate 61 39 20 frame split 51087
    (Carrier.stop 61 schedule gridSmall61x50734) = true := by decide +kernel

theorem entered : Lift.Entry rule 51087 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 51087 (Lift.period 5) = turns split :=
  Lift.order (m:=5) (d:=split) (F:=frame) (w:=rule) (T:=51087) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (51087+i)) 492 (2,2) :=
  Lift.carried (m:=5) (d:=split) (F:=frame) (w:=rule) (T:=51087) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 51087 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small61x50734
