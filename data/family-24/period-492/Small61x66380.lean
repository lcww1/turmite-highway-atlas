import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall61x66380 61 0x6007008000001000001002003000000000001000001000001000001002003000001002003004005000001002003004005006000001002003004005006000001002003004005006000001002003004005006000001002003004005 33 "" 16384 11406
#last_grid gridSmall61x66380 runSmall61x66380

namespace Small61x66380
def rule := Lift.literal 60 [5, 12, 19, 26, 33, 39, 43, 45, 47, 49, 50, 51, 55, 57]
def split : Second.Split 5 := ⟨1,1,3,1,2,2,rfl,rfl,rfl⟩
def frame : Frame := ⟨(25,11),.east⟩
def schedule := 0x6007008000001000001002003000000000001000001000001000001002003000001002003004005000001002003004005006000001002003004005006000001002003004005006000001002003004005006000001002003004005

theorem valid : Carrier.Law rule 61 schedule :=
  Lift.checked (k:=60) (rs:=[5, 12, 19, 26, 33, 39, 43, 45, 47, 49, 50, 51, 55, 57]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 5 rule :=
  Lift.compatible (k:=60) (rs:=[5, 12, 19, 26, 33, 39, 43, 45, 47, 49, 50, 51, 55, 57]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 61 schedule 11406 (start 33) gridSmall61x66380 := runSmall61x66380

theorem grid : Lift.gate 61 39 33 frame split 66854
    (Carrier.stop 61 schedule gridSmall61x66380) = true := by decide +kernel

theorem entered : Lift.Entry rule 66854 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 66854 (Lift.period 5) = turns split :=
  Lift.order (m:=5) (d:=split) (F:=frame) (w:=rule) (T:=66854) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (66854+i)) 492 (2,-2) :=
  Lift.carried (m:=5) (d:=split) (F:=frame) (w:=rule) (T:=66854) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 66854 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small61x66380
