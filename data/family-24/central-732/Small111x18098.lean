import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall111x18098 111 0x1002000000001000001002000001002000000000000001002003004005000000000000001002003004005000001002000000000001002003004000000001002003004005000001000000000001002003004005006007008000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008 12 "" 16384 2185
#last_grid gridSmall111x18098 runSmall111x18098

namespace Small111x18098
def rule := Lift.literal 110 [8, 18, 28, 38, 48, 57, 58, 59, 61, 67, 68, 73, 74, 75, 78, 84, 85, 86, 87, 93, 94, 95, 96, 99, 102, 104, 105, 108, 109, 110]
def split : Second.Split 8 := ⟨3,0,4,2,6,4,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-4,-15),.south⟩
def schedule := 0x1002000000001000001002000001002000000000000001002003004005000000000000001002003004005000001002000000000001002003004000000001002003004005000001000000000001002003004005006007008000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008

theorem valid : Carrier.Law rule 111 schedule :=
  Lift.checked (k:=110) (rs:=[8, 18, 28, 38, 48, 57, 58, 59, 61, 67, 68, 73, 74, 75, 78, 84, 85, 86, 87, 93, 94, 95, 96, 99, 102, 104, 105, 108, 109, 110]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 8 rule :=
  Lift.compatible (k:=110) (rs:=[8, 18, 28, 38, 48, 57, 58, 59, 61, 67, 68, 73, 74, 75, 78, 84, 85, 86, 87, 93, 94, 95, 96, 99, 102, 104, 105, 108, 109, 110]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 111 schedule 2185 (start 12) gridSmall111x18098 := runSmall111x18098

theorem grid : Lift.gate 111 14 12 frame split 18667
    (Carrier.stop 111 schedule gridSmall111x18098) = true := by decide +kernel

theorem entered : Lift.Entry rule 18667 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 18667 (Lift.period 8) = turns split :=
  Lift.order (m:=8) (d:=split) (F:=frame) (w:=rule) (T:=18667) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (18667+i)) 732 (-2,-2) :=
  Lift.carried (m:=8) (d:=split) (F:=frame) (w:=rule) (T:=18667) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 18667 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small111x18098
