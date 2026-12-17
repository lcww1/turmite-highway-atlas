import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall64x23936 64 0x6007008000001000000001000001002000000000000001000000000000000001000001002003004005006007000001002003004005006000001002003004005006000001002003004005006000001002003004005006000001002003004005 27 "" 16384 4361
#last_grid gridSmall64x23936 runSmall64x23936

namespace Small64x23936
def rule := Lift.literal 63 [5, 12, 19, 26, 33, 41, 43, 44, 45, 46, 47, 49, 50, 51, 52, 55, 57, 58, 60]
def split : Second.Split 5 := ⟨0,3,4,2,0,1,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-5,24),.north⟩
def schedule := 0x6007008000001000000001000001002000000000000001000000000000000001000001002003004005006007000001002003004005006000001002003004005006000001002003004005006000001002003004005006000001002003004005

theorem valid : Carrier.Law rule 64 schedule :=
  Lift.checked (k:=63) (rs:=[5, 12, 19, 26, 33, 41, 43, 44, 45, 46, 47, 49, 50, 51, 52, 55, 57, 58, 60]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 5 rule :=
  Lift.compatible (k:=63) (rs:=[5, 12, 19, 26, 33, 41, 43, 44, 45, 46, 47, 49, 50, 51, 52, 55, 57, 58, 60]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 64 schedule 4361 (start 27) gridSmall64x23936 := runSmall64x23936

theorem grid : Lift.gate 64 13 27 frame split 24321
    (Carrier.stop 64 schedule gridSmall64x23936) = true := by decide +kernel

theorem entered : Lift.Entry rule 24321 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 24321 (Lift.period 5) = turns split :=
  Lift.order (m:=5) (d:=split) (F:=frame) (w:=rule) (T:=24321) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (24321+i)) 492 (2,2) :=
  Lift.carried (m:=5) (d:=split) (F:=frame) (w:=rule) (T:=24321) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 24321 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small64x23936
