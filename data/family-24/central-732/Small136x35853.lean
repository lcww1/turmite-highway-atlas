import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall136x35853 136 0x1000000001000001000000000000000001002000000000001000000001002003004005006007008000001002003004005006007008009000001002003004005006007008000000001000000001002000001000000001000000001002003004000000000001000001002000001000000000000001002003004005006007008000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008 26 "" 16384 5268
#last_grid gridSmall136x35853 runSmall136x35853

namespace Small136x35853
def rule := Lift.literal 135 [8, 18, 28, 38, 48, 57, 58, 59, 60, 62, 65, 67, 68, 69, 74, 75, 77, 78, 80, 83, 84, 86, 87, 96, 106, 115, 116, 118, 119, 120, 123, 124, 125, 126, 127, 129, 131, 132, 134, 135]
def split : Second.Split 8 := ⟨3,0,3,2,6,5,rfl,rfl,rfl⟩
def frame : Frame := ⟨(11,-27),.east⟩
def schedule := 0x1000000001000001000000000000000001002000000000001000000001002003004005006007008000001002003004005006007008009000001002003004005006007008000000001000000001002000001000000001000000001002003004000000000001000001002000001000000000000001002003004005006007008000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008

theorem valid : Carrier.Law rule 136 schedule :=
  Lift.checked (k:=135) (rs:=[8, 18, 28, 38, 48, 57, 58, 59, 60, 62, 65, 67, 68, 69, 74, 75, 77, 78, 80, 83, 84, 86, 87, 96, 106, 115, 116, 118, 119, 120, 123, 124, 125, 126, 127, 129, 131, 132, 134, 135]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 8 rule :=
  Lift.compatible (k:=135) (rs:=[8, 18, 28, 38, 48, 57, 58, 59, 60, 62, 65, 67, 68, 69, 74, 75, 77, 78, 80, 83, 84, 86, 87, 96, 106, 115, 116, 118, 119, 120, 123, 124, 125, 126, 127, 129, 131, 132, 134, 135]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 136 schedule 5268 (start 26) gridSmall136x35853 := runSmall136x35853

theorem grid : Lift.gate 136 15 26 frame split 36422
    (Carrier.stop 136 schedule gridSmall136x35853) = true := by decide +kernel

theorem entered : Lift.Entry rule 36422 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 36422 (Lift.period 8) = turns split :=
  Lift.order (m:=8) (d:=split) (F:=frame) (w:=rule) (T:=36422) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (36422+i)) 732 (2,-2) :=
  Lift.carried (m:=8) (d:=split) (F:=frame) (w:=rule) (T:=36422) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 36422 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small136x35853
