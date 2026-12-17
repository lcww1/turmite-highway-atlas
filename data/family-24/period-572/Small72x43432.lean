import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall72x43432 72 0x7008000001000001002003000000001000000001000000000000001000000001002003004000000001002003004005006000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006 19 "" 16384 8299
#last_grid gridSmall72x43432 runSmall72x43432

namespace Small72x43432
def rule := Lift.literal 71 [6, 14, 22, 30, 38, 45, 46, 51, 52, 54, 55, 56, 57, 59, 60, 62, 63, 67, 69]
def split : Second.Split 6 := ⟨2,0,0,1,4,6,rfl,rfl,rfl⟩
def frame : Frame := ⟨(17,22),.north⟩
def schedule := 0x7008000001000001002003000000001000000001000000000000001000000001002003004000000001002003004005006000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006

theorem valid : Carrier.Law rule 72 schedule :=
  Lift.checked (k:=71) (rs:=[6, 14, 22, 30, 38, 45, 46, 51, 52, 54, 55, 56, 57, 59, 60, 62, 63, 67, 69]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 6 rule :=
  Lift.compatible (k:=71) (rs:=[6, 14, 22, 30, 38, 45, 46, 51, 52, 54, 55, 56, 57, 59, 60, 62, 63, 67, 69]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 72 schedule 8299 (start 19) gridSmall72x43432 := runSmall72x43432

theorem grid : Lift.gate 72 13 19 frame split 43921
    (Carrier.stop 72 schedule gridSmall72x43432) = true := by decide +kernel

theorem entered : Lift.Entry rule 43921 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 43921 (Lift.period 6) = turns split :=
  Lift.order (m:=6) (d:=split) (F:=frame) (w:=rule) (T:=43921) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (43921+i)) 572 (2,2) :=
  Lift.carried (m:=6) (d:=split) (F:=frame) (w:=rule) (T:=43921) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 43921 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small72x43432
