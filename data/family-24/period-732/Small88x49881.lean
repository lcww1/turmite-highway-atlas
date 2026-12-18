import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall88x49881 88 0x9000001000001000001000000000000001000000001002003000000001002003000001000000000000000000000001002003004005006007008000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008 18 "" 16384 8296
#last_grid gridSmall88x49881 runSmall88x49881

namespace Small88x49881
def rule := Lift.literal 87 [8, 18, 28, 38, 48, 57, 58, 59, 60, 61, 62, 63, 65, 69, 70, 74, 75, 77, 78, 79, 80, 82, 84, 86]
def split : Second.Split 8 := ⟨4,5,5,1,1,3,rfl,rfl,rfl⟩
def frame : Frame := ⟨(15,-23),.east⟩
def schedule := 0x9000001000001000001000000000000001000000001002003000000001002003000001000000000000000000000001002003004005006007008000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008

theorem valid : Carrier.Law rule 88 schedule :=
  Lift.checked (k:=87) (rs:=[8, 18, 28, 38, 48, 57, 58, 59, 60, 61, 62, 63, 65, 69, 70, 74, 75, 77, 78, 79, 80, 82, 84, 86]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 8 rule :=
  Lift.compatible (k:=87) (rs:=[8, 18, 28, 38, 48, 57, 58, 59, 60, 61, 62, 63, 65, 69, 70, 74, 75, 77, 78, 79, 80, 82, 84, 86]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 88 schedule 8296 (start 18) gridSmall88x49881 := runSmall88x49881

theorem grid : Lift.gate 88 15 18 frame split 50402
    (Carrier.stop 88 schedule gridSmall88x49881) = true := by decide +kernel

theorem entered : Lift.Entry rule 50402 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 50402 (Lift.period 8) = turns split :=
  Lift.order (m:=8) (d:=split) (F:=frame) (w:=rule) (T:=50402) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (50402+i)) 732 (2,-2) :=
  Lift.carried (m:=8) (d:=split) (F:=frame) (w:=rule) (T:=50402) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 50402 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small88x49881
