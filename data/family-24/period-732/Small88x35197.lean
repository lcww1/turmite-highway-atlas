import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall88x35197 88 0x900a00b00c000000000001002000001000001002000001000001000000001002000001002000000001000000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008 21 "" 16384 4386
#last_grid gridSmall88x35197 runSmall88x35197

namespace Small88x35197
def rule := Lift.literal 87 [8, 18, 28, 38, 48, 58, 59, 61, 62, 65, 68, 69, 71, 73, 76, 78, 81, 82, 83]
def split : Second.Split 8 := ⟨0,5,6,5,1,2,rfl,rfl,rfl⟩
def frame : Frame := ⟨(7,-23),.east⟩
def schedule := 0x900a00b00c000000000001002000001000001002000001000001000000001002000001002000000001000000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008

theorem valid : Carrier.Law rule 88 schedule :=
  Lift.checked (k:=87) (rs:=[8, 18, 28, 38, 48, 58, 59, 61, 62, 65, 68, 69, 71, 73, 76, 78, 81, 82, 83]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 8 rule :=
  Lift.compatible (k:=87) (rs:=[8, 18, 28, 38, 48, 58, 59, 61, 62, 65, 68, 69, 71, 73, 76, 78, 81, 82, 83]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 88 schedule 4386 (start 21) gridSmall88x35197 := runSmall88x35197

theorem grid : Lift.gate 88 15 21 frame split 35798
    (Carrier.stop 88 schedule gridSmall88x35197) = true := by decide +kernel

theorem entered : Lift.Entry rule 35798 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 35798 (Lift.period 8) = turns split :=
  Lift.order (m:=8) (d:=split) (F:=frame) (w:=rule) (T:=35798) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (35798+i)) 732 (2,-2) :=
  Lift.carried (m:=8) (d:=split) (F:=frame) (w:=rule) (T:=35798) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 35798 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small88x35197
