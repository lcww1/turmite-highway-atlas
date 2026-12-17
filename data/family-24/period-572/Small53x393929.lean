import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall53x393929 53 0x1000001002000000001002000000001002003004000001002000001002003004000001002003004005000001002003004005000001002003004005000001002003004005000001002003004 62 "" 16384 87700
#last_grid gridSmall53x393929 runSmall53x393929

namespace Small53x393929
def rule := Lift.literal 52 [4, 10, 16, 22, 28, 33, 36, 41, 42, 45, 46, 49, 51, 52]
def split : Second.Split 4 := ⟨0,1,2,1,1,2,rfl,rfl,rfl⟩
def frame : Frame := ⟨(23,-31),.east⟩
def schedule := 0x1000001002000000001002000000001002003004000001002000001002003004000001002003004005000001002003004005000001002003004005000001002003004005000001002003004

theorem valid : Carrier.Law rule 53 schedule :=
  Lift.checked (k:=52) (rs:=[4, 10, 16, 22, 28, 33, 36, 41, 42, 45, 46, 49, 51, 52]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 4 rule :=
  Lift.compatible (k:=52) (rs:=[4, 10, 16, 22, 28, 33, 36, 41, 42, 45, 46, 49, 51, 52]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 53 schedule 87700 (start 62) gridSmall53x393929 := runSmall53x393929

theorem grid : Lift.gate 53 30 62 frame split 394282
    (Carrier.stop 53 schedule gridSmall53x393929) = true := by decide +kernel

theorem entered : Lift.Entry rule 394282 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 394282 (Lift.period 4) = turns split :=
  Lift.order (m:=4) (d:=split) (F:=frame) (w:=rule) (T:=394282) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (394282+i)) 412 (2,-2) :=
  Lift.carried (m:=4) (d:=split) (F:=frame) (w:=rule) (T:=394282) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 394282 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small53x393929
