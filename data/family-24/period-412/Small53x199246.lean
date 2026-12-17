import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall53x199246 53 0x1002003000001000000001000000000000001000000000001000001002003004005000001002003004005000001002003004005000001002003004005000001002003004005000001002003004 43 "" 16384 51620
#last_grid gridSmall53x199246 runSmall53x199246

namespace Small53x199246
def rule := Lift.literal 52 [4, 10, 16, 22, 28, 34, 36, 37, 38, 40, 41, 42, 43, 45, 46, 48, 52]
def split : Second.Split 4 := ⟨0,0,4,1,2,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(34,9),.north⟩
def schedule := 0x1002003000001000000001000000000000001000000000001000001002003004005000001002003004005000001002003004005000001002003004005000001002003004005000001002003004

theorem valid : Carrier.Law rule 53 schedule :=
  Lift.checked (k:=52) (rs:=[4, 10, 16, 22, 28, 34, 36, 37, 38, 40, 41, 42, 43, 45, 46, 48, 52]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 4 rule :=
  Lift.compatible (k:=52) (rs:=[4, 10, 16, 22, 28, 34, 36, 37, 38, 40, 41, 42, 43, 45, 46, 48, 52]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 53 schedule 51620 (start 43) gridSmall53x199246 := runSmall53x199246

theorem grid : Lift.gate 53 63 43 frame split 199567
    (Carrier.stop 53 schedule gridSmall53x199246) = true := by decide +kernel

theorem entered : Lift.Entry rule 199567 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 199567 (Lift.period 4) = turns split :=
  Lift.order (m:=4) (d:=split) (F:=frame) (w:=rule) (T:=199567) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (199567+i)) 412 (2,2) :=
  Lift.carried (m:=4) (d:=split) (F:=frame) (w:=rule) (T:=199567) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 199567 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small53x199246
