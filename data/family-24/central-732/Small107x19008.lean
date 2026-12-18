import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall107x19008 107 0x1000000000001000000001002000000000000001002003004005000001000001000001000000000001002003004000001000000000000001002003004005006000001000000000001002003004005006007008000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008 20 "" 16384 2456
#last_grid gridSmall107x19008 runSmall107x19008

namespace Small107x19008
def rule := Lift.literal 106 [8, 18, 28, 38, 48, 57, 58, 59, 61, 68, 69, 70, 71, 73, 78, 79, 80, 82, 84, 86, 92, 93, 94, 95, 98, 99, 101, 102, 103, 105, 106]
def split : Second.Split 8 := ⟨1,6,4,4,0,4,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-5,-16),.south⟩
def schedule := 0x1000000000001000000001002000000000000001002003004005000001000001000001000000000001002003004000001000000000000001002003004005006000001000000000001002003004005006007008000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008

theorem valid : Carrier.Law rule 107 schedule :=
  Lift.checked (k:=106) (rs:=[8, 18, 28, 38, 48, 57, 58, 59, 61, 68, 69, 70, 71, 73, 78, 79, 80, 82, 84, 86, 92, 93, 94, 95, 98, 99, 101, 102, 103, 105, 106]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 8 rule :=
  Lift.compatible (k:=106) (rs:=[8, 18, 28, 38, 48, 57, 58, 59, 61, 68, 69, 70, 71, 73, 78, 79, 80, 82, 84, 86, 92, 93, 94, 95, 98, 99, 101, 102, 103, 105, 106]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 107 schedule 2456 (start 20) gridSmall107x19008 := runSmall107x19008

theorem grid : Lift.gate 107 13 20 frame split 19565
    (Carrier.stop 107 schedule gridSmall107x19008) = true := by decide +kernel

theorem entered : Lift.Entry rule 19565 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 19565 (Lift.period 8) = turns split :=
  Lift.order (m:=8) (d:=split) (F:=frame) (w:=rule) (T:=19565) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (19565+i)) 732 (-2,-2) :=
  Lift.carried (m:=8) (d:=split) (F:=frame) (w:=rule) (T:=19565) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 19565 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small107x19008
