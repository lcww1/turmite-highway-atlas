import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall73x28686 73 0x7008000001000001000000001002003004005006007000000001002000000001002003000001000000001002003004005006000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006 26 "" 16384 4000
#last_grid gridSmall73x28686 runSmall73x28686

namespace Small73x28686
def rule := Lift.literal 72 [6, 14, 22, 30, 38, 45, 46, 48, 52, 53, 56, 57, 65, 66, 68, 70]
def split : Second.Split 6 := ⟨1,3,1,2,1,5,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-19,-16),.south⟩
def schedule := 0x7008000001000001000000001002003004005006007000000001002000000001002003000001000000001002003004005006000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006

theorem valid : Carrier.Law rule 73 schedule :=
  Lift.checked (k:=72) (rs:=[6, 14, 22, 30, 38, 45, 46, 48, 52, 53, 56, 57, 65, 66, 68, 70]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 6 rule :=
  Lift.compatible (k:=72) (rs:=[6, 14, 22, 30, 38, 45, 46, 48, 52, 53, 56, 57, 65, 66, 68, 70]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 73 schedule 4000 (start 26) gridSmall73x28686 := runSmall73x28686

theorem grid : Lift.gate 73 17 26 frame split 29217
    (Carrier.stop 73 schedule gridSmall73x28686) = true := by decide +kernel

theorem entered : Lift.Entry rule 29217 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 29217 (Lift.period 6) = turns split :=
  Lift.order (m:=6) (d:=split) (F:=frame) (w:=rule) (T:=29217) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (29217+i)) 572 (-2,-2) :=
  Lift.carried (m:=6) (d:=split) (F:=frame) (w:=rule) (T:=29217) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 29217 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small73x28686
