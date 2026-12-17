import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall54x343885 54 0x5006007008000000000001000001002003000001000000001000000001002003004005006000001002003004005000001002003004005000001002003004005000001002003004005000001002003004 61 "" 16384 76163
#last_grid gridSmall54x343885 runSmall54x343885

namespace Small54x343885
def rule := Lift.literal 53 [4, 10, 16, 22, 28, 35, 36, 38, 39, 41, 45, 47, 48, 49]
def split : Second.Split 4 := ⟨0,1,4,1,1,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(35,32),.north⟩
def schedule := 0x5006007008000000000001000001002003000001000000001000000001002003004005006000001002003004005000001002003004005000001002003004005000001002003004005000001002003004

theorem valid : Carrier.Law rule 54 schedule :=
  Lift.checked (k:=53) (rs:=[4, 10, 16, 22, 28, 35, 36, 38, 39, 41, 45, 47, 48, 49]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 4 rule :=
  Lift.compatible (k:=53) (rs:=[4, 10, 16, 22, 28, 35, 36, 38, 39, 41, 45, 47, 48, 49]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 54 schedule 76163 (start 61) gridSmall54x343885 := runSmall54x343885

theorem grid : Lift.gate 54 61 61 frame split 344009
    (Carrier.stop 54 schedule gridSmall54x343885) = true := by decide +kernel

theorem entered : Lift.Entry rule 344009 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 344009 (Lift.period 4) = turns split :=
  Lift.order (m:=4) (d:=split) (F:=frame) (w:=rule) (T:=344009) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (344009+i)) 412 (2,2) :=
  Lift.carried (m:=4) (d:=split) (F:=frame) (w:=rule) (T:=344009) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 344009 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small54x343885
