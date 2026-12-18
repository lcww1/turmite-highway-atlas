import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall118x16884 118 0x1002003004000001002003004000001002000001002000001002000000000001002003004005006007008000001002000001002000000001002003000001002000001000001002000001002003004005000000000001000000001002003004005006007008000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008 15 "" 16384 2313
#last_grid gridSmall118x16884 runSmall118x16884

namespace Small118x16884
def rule := Lift.literal 117 [8, 18, 28, 38, 48, 57, 58, 60, 61, 62, 68, 71, 73, 76, 80, 81, 84, 87, 96, 97, 98, 101, 104, 107, 112, 117]
def split : Second.Split 8 := ⟨5,4,3,0,2,5,rfl,rfl,rfl⟩
def frame : Frame := ⟨(0,-17),.south⟩
def schedule := 0x1002003004000001002003004000001002000001002000001002000000000001002003004005006007008000001002000001002000000001002003000001002000001000001002000001002003004005000000000001000000001002003004005006007008000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008

theorem valid : Carrier.Law rule 118 schedule :=
  Lift.checked (k:=117) (rs:=[8, 18, 28, 38, 48, 57, 58, 60, 61, 62, 68, 71, 73, 76, 80, 81, 84, 87, 96, 97, 98, 101, 104, 107, 112, 117]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 8 rule :=
  Lift.compatible (k:=117) (rs:=[8, 18, 28, 38, 48, 57, 58, 60, 61, 62, 68, 71, 73, 76, 80, 81, 84, 87, 96, 97, 98, 101, 104, 107, 112, 117]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 118 schedule 2313 (start 15) gridSmall118x16884 := runSmall118x16884

theorem grid : Lift.gate 118 13 15 frame split 17079
    (Carrier.stop 118 schedule gridSmall118x16884) = true := by decide +kernel

theorem entered : Lift.Entry rule 17079 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 17079 (Lift.period 8) = turns split :=
  Lift.order (m:=8) (d:=split) (F:=frame) (w:=rule) (T:=17079) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (17079+i)) 732 (-2,-2) :=
  Lift.carried (m:=8) (d:=split) (F:=frame) (w:=rule) (T:=17079) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 17079 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small118x16884
