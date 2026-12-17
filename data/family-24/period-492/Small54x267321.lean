import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall54x267321 54 0x1002000000000001000001002000000001000000001002003004005006007008000001002003004005000001002003004005000001002003004005000001002003004005000001002003004 46 "" 16384 60875
#last_grid gridSmall54x267321 runSmall54x267321

namespace Small54x267321
def rule := Lift.literal 53 [4, 10, 16, 22, 28, 37, 38, 40, 41, 44, 46, 47, 48, 51, 52, 53]
def split : Second.Split 4 := ⟨1,2,4,0,0,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(6,-66),.east⟩
def schedule := 0x1002000000000001000001002000000001000000001002003004005006007008000001002003004005000001002003004005000001002003004005000001002003004005000001002003004

theorem valid : Carrier.Law rule 54 schedule :=
  Lift.checked (k:=53) (rs:=[4, 10, 16, 22, 28, 37, 38, 40, 41, 44, 46, 47, 48, 51, 52, 53]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 4 rule :=
  Lift.compatible (k:=53) (rs:=[4, 10, 16, 22, 28, 37, 38, 40, 41, 44, 46, 47, 48, 51, 52, 53]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 54 schedule 60875 (start 46) gridSmall54x267321 := runSmall54x267321

theorem grid : Lift.gate 54 24 46 frame split 267616
    (Carrier.stop 54 schedule gridSmall54x267321) = true := by decide +kernel

theorem entered : Lift.Entry rule 267616 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 267616 (Lift.period 4) = turns split :=
  Lift.order (m:=4) (d:=split) (F:=frame) (w:=rule) (T:=267616) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (267616+i)) 412 (2,-2) :=
  Lift.carried (m:=4) (d:=split) (F:=frame) (w:=rule) (T:=267616) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 267616 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small54x267321
