import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall61x74785 61 0x100200300400000000100000100000100000000100200300400500600700800900a000001002003004005006000001002003004005006000001002003004005006000001002003004005006000001002003004005 41 "" 16384 12009
#last_grid gridSmall61x74785 runSmall61x74785

namespace Small61x74785
def rule := Lift.literal 60 [5, 12, 19, 26, 33, 44, 45, 47, 49, 51, 52, 57, 58, 59, 60]
def split : Second.Split 5 := ⟨1,2,5,1,1,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(4,-34),.east⟩
def schedule := 0x100200300400000000100000100000100000000100200300400500600700800900a000001002003004005006000001002003004005006000001002003004005006000001002003004005006000001002003004005

theorem valid : Carrier.Law rule 61 schedule :=
  Lift.checked (k:=60) (rs:=[5, 12, 19, 26, 33, 44, 45, 47, 49, 51, 52, 57, 58, 59, 60]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 5 rule :=
  Lift.compatible (k:=60) (rs:=[5, 12, 19, 26, 33, 44, 45, 47, 49, 51, 52, 57, 58, 59, 60]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 61 schedule 12009 (start 41) gridSmall61x74785 := runSmall61x74785

theorem grid : Lift.gate 61 14 41 frame split 75400
    (Carrier.stop 61 schedule gridSmall61x74785) = true := by decide +kernel

theorem entered : Lift.Entry rule 75400 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 75400 (Lift.period 5) = turns split :=
  Lift.order (m:=5) (d:=split) (F:=frame) (w:=rule) (T:=75400) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (75400+i)) 492 (2,-2) :=
  Lift.carried (m:=5) (d:=split) (F:=frame) (w:=rule) (T:=75400) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 75400 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small61x74785
