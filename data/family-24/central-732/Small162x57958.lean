import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall162x57958 162 0x1000000000000000000001000001000000000000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008000000000000000000001002003004000001002000000000000001000001002000001000000001000000000000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008 25 "" 16384 9859
#last_grid gridSmall162x57958 runSmall162x57958

namespace Small162x57958
def rule := Lift.literal 161 [8, 18, 28, 38, 48, 58, 59, 60, 61, 63, 64, 66, 69, 71, 72, 73, 74, 77, 82, 83, 84, 85, 86, 87, 96, 106, 116, 126, 136, 146, 147, 148, 149, 151, 153, 154, 155, 156, 157, 158, 160, 161]
def split : Second.Split 8 := ⟨4,1,5,1,5,3,rfl,rfl,rfl⟩
def frame : Frame := ⟨(13,16),.north⟩
def schedule := 0x1000000000000000000001000001000000000000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008000000000000000000001002003004000001002000000000000001000001002000001000000001000000000000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008

theorem valid : Carrier.Law rule 162 schedule :=
  Lift.checked (k:=161) (rs:=[8, 18, 28, 38, 48, 58, 59, 60, 61, 63, 64, 66, 69, 71, 72, 73, 74, 77, 82, 83, 84, 85, 86, 87, 96, 106, 116, 126, 136, 146, 147, 148, 149, 151, 153, 154, 155, 156, 157, 158, 160, 161]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 8 rule :=
  Lift.compatible (k:=161) (rs:=[8, 18, 28, 38, 48, 58, 59, 60, 61, 63, 64, 66, 69, 71, 72, 73, 74, 77, 82, 83, 84, 85, 86, 87, 96, 106, 116, 126, 136, 146, 147, 148, 149, 151, 153, 154, 155, 156, 157, 158, 160, 161]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 162 schedule 9859 (start 25) gridSmall162x57958 := runSmall162x57958

theorem grid : Lift.gate 162 18 25 frame split 58509
    (Carrier.stop 162 schedule gridSmall162x57958) = true := by decide +kernel

theorem entered : Lift.Entry rule 58509 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 58509 (Lift.period 8) = turns split :=
  Lift.order (m:=8) (d:=split) (F:=frame) (w:=rule) (T:=58509) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (58509+i)) 732 (2,2) :=
  Lift.carried (m:=8) (d:=split) (F:=frame) (w:=rule) (T:=58509) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 58509 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small162x57958
