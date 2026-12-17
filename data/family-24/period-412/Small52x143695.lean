import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall52x143695 52 0x5000000001002003004005006007000000000001000001002000001002003004005000001002003004005000001002003004005000001002003004005000001002003004005000001002003004 46 "" 16384 27735
#last_grid gridSmall52x143695 runSmall52x143695

namespace Small52x143695
def rule := Lift.literal 51 [4, 10, 16, 22, 28, 34, 37, 39, 40, 41, 49, 50]
def split : Second.Split 4 := ⟨0,2,1,1,0,3,rfl,rfl,rfl⟩
def frame : Frame := ⟨(28,-8),.east⟩
def schedule := 0x5000000001002003004005006007000000000001000001002000001002003004005000001002003004005000001002003004005000001002003004005000001002003004005000001002003004

theorem valid : Carrier.Law rule 52 schedule :=
  Lift.checked (k:=51) (rs:=[4, 10, 16, 22, 28, 34, 37, 39, 40, 41, 49, 50]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 4 rule :=
  Lift.compatible (k:=51) (rs:=[4, 10, 16, 22, 28, 34, 37, 39, 40, 41, 49, 50]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 52 schedule 27735 (start 46) gridSmall52x143695 := runSmall52x143695

theorem grid : Lift.gate 52 26 46 frame split 144044
    (Carrier.stop 52 schedule gridSmall52x143695) = true := by decide +kernel

theorem entered : Lift.Entry rule 144044 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 144044 (Lift.period 4) = turns split :=
  Lift.order (m:=4) (d:=split) (F:=frame) (w:=rule) (T:=144044) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (144044+i)) 412 (2,-2) :=
  Lift.carried (m:=4) (d:=split) (F:=frame) (w:=rule) (T:=144044) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 144044 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small52x143695
