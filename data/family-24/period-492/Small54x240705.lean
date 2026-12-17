import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall54x240705 54 0x1002003000001002003004000000000001000000000001000001000001002003004005000001002003004005000001002003004005000001002003004005000001002003004005000001002003004 52 "" 16384 56652
#last_grid gridSmall54x240705 runSmall54x240705

namespace Small54x240705
def rule := Lift.literal 53 [4, 10, 16, 22, 28, 34, 36, 38, 39, 40, 42, 43, 44, 49, 53]
def split : Second.Split 4 := ⟨1,0,3,0,2,1,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-40,36),.west⟩
def schedule := 0x1002003000001002003004000000000001000000000001000001000001002003004005000001002003004005000001002003004005000001002003004005000001002003004005000001002003004

theorem valid : Carrier.Law rule 54 schedule :=
  Lift.checked (k:=53) (rs:=[4, 10, 16, 22, 28, 34, 36, 38, 39, 40, 42, 43, 44, 49, 53]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 4 rule :=
  Lift.compatible (k:=53) (rs:=[4, 10, 16, 22, 28, 34, 36, 38, 39, 40, 42, 43, 44, 49, 53]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 54 schedule 56652 (start 52) gridSmall54x240705 := runSmall54x240705

theorem grid : Lift.gate 54 31 52 frame split 240844
    (Carrier.stop 54 schedule gridSmall54x240705) = true := by decide +kernel

theorem entered : Lift.Entry rule 240844 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 240844 (Lift.period 4) = turns split :=
  Lift.order (m:=4) (d:=split) (F:=frame) (w:=rule) (T:=240844) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (240844+i)) 412 (-2,2) :=
  Lift.carried (m:=4) (d:=split) (F:=frame) (w:=rule) (T:=240844) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 240844 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small54x240705
