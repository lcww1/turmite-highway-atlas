import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall61x21899 61 0x1000000000000000001000001002000001002003000000001002003004005006007008000001002003004005006000001002003004005006000001002003004005006000001002003004005006000001002003004005 20 "" 16384 3303
#last_grid gridSmall61x21899 runSmall61x21899

namespace Small61x21899
def rule := Lift.literal 60 [5, 12, 19, 26, 33, 42, 43, 47, 50, 52, 53, 54, 55, 56, 58, 59, 60]
def split : Second.Split 5 := ⟨0,3,1,2,0,4,rfl,rfl,rfl⟩
def frame : Frame := ⟨(20,4),.east⟩
def schedule := 0x1000000000000000001000001002000001002003000000001002003004005006007008000001002003004005006000001002003004005006000001002003004005006000001002003004005006000001002003004005

theorem valid : Carrier.Law rule 61 schedule :=
  Lift.checked (k:=60) (rs:=[5, 12, 19, 26, 33, 42, 43, 47, 50, 52, 53, 54, 55, 56, 58, 59, 60]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 5 rule :=
  Lift.compatible (k:=60) (rs:=[5, 12, 19, 26, 33, 42, 43, 47, 50, 52, 53, 54, 55, 56, 58, 59, 60]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 61 schedule 3303 (start 20) gridSmall61x21899 := runSmall61x21899

theorem grid : Lift.gate 61 29 20 frame split 22284
    (Carrier.stop 61 schedule gridSmall61x21899) = true := by decide +kernel

theorem entered : Lift.Entry rule 22284 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 22284 (Lift.period 5) = turns split :=
  Lift.order (m:=5) (d:=split) (F:=frame) (w:=rule) (T:=22284) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (22284+i)) 492 (2,-2) :=
  Lift.carried (m:=5) (d:=split) (F:=frame) (w:=rule) (T:=22284) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 22284 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small61x21899
