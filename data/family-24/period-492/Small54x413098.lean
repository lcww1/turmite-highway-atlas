import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall54x413098 54 0x5006007008000001002003004005000001000000001002000000000001002003004005006000001002003004005000001002003004005000001002003004005000001002003004005000001002003004 62 "" 16384 83579
#last_grid gridSmall54x413098 runSmall54x413098

namespace Small54x413098
def rule := Lift.literal 53 [4, 10, 16, 22, 28, 35, 36, 37, 40, 41, 43, 49]
def split : Second.Split 4 := ⟨0,0,3,1,2,1,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-54,-33),.south⟩
def schedule := 0x5006007008000001002003004005000001000000001002000000000001002003004005006000001002003004005000001002003004005000001002003004005000001002003004005000001002003004

theorem valid : Carrier.Law rule 54 schedule :=
  Lift.checked (k:=53) (rs:=[4, 10, 16, 22, 28, 35, 36, 37, 40, 41, 43, 49]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 4 rule :=
  Lift.compatible (k:=53) (rs:=[4, 10, 16, 22, 28, 35, 36, 37, 40, 41, 43, 49]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 54 schedule 83579 (start 62) gridSmall54x413098 := runSmall54x413098

theorem grid : Lift.gate 54 25 62 frame split 413419
    (Carrier.stop 54 schedule gridSmall54x413098) = true := by decide +kernel

theorem entered : Lift.Entry rule 413419 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 413419 (Lift.period 4) = turns split :=
  Lift.order (m:=4) (d:=split) (F:=frame) (w:=rule) (T:=413419) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (413419+i)) 412 (-2,-2) :=
  Lift.carried (m:=4) (d:=split) (F:=frame) (w:=rule) (T:=413419) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 413419 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small54x413098
