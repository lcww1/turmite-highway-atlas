import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall53x27151 53 0x5000000000000001002000001002000000001002003000001002003004005006007008000001002003004005000001002003004005000001002003004005000001002003004005000001002003004 26 "" 16384 4821
#last_grid gridSmall53x27151 runSmall53x27151

namespace Small53x27151
def rule := Lift.literal 52 [4, 10, 16, 22, 28, 37, 41, 42, 45, 48, 49, 50, 51]
def split : Second.Split 4 := ⟨0,2,3,1,0,1,rfl,rfl,rfl⟩
def frame : Frame := ⟨(18,-6),.east⟩
def schedule := 0x5000000000000001002000001002000000001002003000001002003004005006007008000001002003004005000001002003004005000001002003004005000001002003004005000001002003004

theorem valid : Carrier.Law rule 53 schedule :=
  Lift.checked (k:=52) (rs:=[4, 10, 16, 22, 28, 37, 41, 42, 45, 48, 49, 50, 51]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 4 rule :=
  Lift.compatible (k:=52) (rs:=[4, 10, 16, 22, 28, 37, 41, 42, 45, 48, 49, 50, 51]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 53 schedule 4821 (start 26) gridSmall53x27151 := runSmall53x27151

theorem grid : Lift.gate 53 20 26 frame split 27500
    (Carrier.stop 53 schedule gridSmall53x27151) = true := by decide +kernel

theorem entered : Lift.Entry rule 27500 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 27500 (Lift.period 4) = turns split :=
  Lift.order (m:=4) (d:=split) (F:=frame) (w:=rule) (T:=27500) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (27500+i)) 412 (2,-2) :=
  Lift.carried (m:=4) (d:=split) (F:=frame) (w:=rule) (T:=27500) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 27500 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small53x27151
