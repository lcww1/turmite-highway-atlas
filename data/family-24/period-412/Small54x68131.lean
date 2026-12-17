import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall54x68131 54 0x1000001002003004000001000000000001002003000000000001000001002003004005000001002003004005000001002003004005000001002003004005000001002003004005000001002003004 31 "" 16384 14569
#last_grid gridSmall54x68131 runSmall54x68131

namespace Small54x68131
def rule := Lift.literal 53 [4, 10, 16, 22, 28, 34, 36, 37, 38, 42, 43, 44, 46, 51, 53]
def split : Second.Split 4 := ⟨0,2,2,1,0,2,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-21,35),.west⟩
def schedule := 0x1000001002003004000001000000000001002003000000000001000001002003004005000001002003004005000001002003004005000001002003004005000001002003004005000001002003004

theorem valid : Carrier.Law rule 54 schedule :=
  Lift.checked (k:=53) (rs:=[4, 10, 16, 22, 28, 34, 36, 37, 38, 42, 43, 44, 46, 51, 53]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 4 rule :=
  Lift.compatible (k:=53) (rs:=[4, 10, 16, 22, 28, 34, 36, 37, 38, 42, 43, 44, 46, 51, 53]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 54 schedule 14569 (start 31) gridSmall54x68131 := runSmall54x68131

theorem grid : Lift.gate 54 15 31 frame split 68510
    (Carrier.stop 54 schedule gridSmall54x68131) = true := by decide +kernel

theorem entered : Lift.Entry rule 68510 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 68510 (Lift.period 4) = turns split :=
  Lift.order (m:=4) (d:=split) (F:=frame) (w:=rule) (T:=68510) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (68510+i)) 412 (-2,2) :=
  Lift.carried (m:=4) (d:=split) (F:=frame) (w:=rule) (T:=68510) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 68510 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small54x68131
