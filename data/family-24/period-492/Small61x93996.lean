import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall61x93996 61 0x6000000000001000001002000001000001002000001002003004005000001000001002003004005000001002003004005006000001002003004005006000001002003004005006000001002003004005006000001002003004005 35 "" 16384 16927
#last_grid gridSmall61x93996 runSmall61x93996

namespace Small61x93996
def rule := Lift.literal 60 [5, 12, 19, 26, 33, 39, 41, 47, 50, 52, 55, 57, 58, 59]
def split : Second.Split 5 := ⟨1,1,1,1,2,4,rfl,rfl,rfl⟩
def frame : Frame := ⟨(21,18),.north⟩
def schedule := 0x6000000000001000001002000001000001002000001002003004005000001000001002003004005000001002003004005006000001002003004005006000001002003004005006000001002003004005006000001002003004005

theorem valid : Carrier.Law rule 61 schedule :=
  Lift.checked (k:=60) (rs:=[5, 12, 19, 26, 33, 39, 41, 47, 50, 52, 55, 57, 58, 59]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 5 rule :=
  Lift.compatible (k:=60) (rs:=[5, 12, 19, 26, 33, 39, 41, 47, 50, 52, 55, 57, 58, 59]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 61 schedule 16927 (start 35) gridSmall61x93996 := runSmall61x93996

theorem grid : Lift.gate 61 24 35 frame split 94369
    (Carrier.stop 61 schedule gridSmall61x93996) = true := by decide +kernel

theorem entered : Lift.Entry rule 94369 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 94369 (Lift.period 5) = turns split :=
  Lift.order (m:=5) (d:=split) (F:=frame) (w:=rule) (T:=94369) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (94369+i)) 492 (2,2) :=
  Lift.carried (m:=5) (d:=split) (F:=frame) (w:=rule) (T:=94369) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 94369 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small61x93996
