import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall52x45501 52 0x5000001000000000001000001002003000001002000000001002003004005006007000001002003004005000001002003004005000001002003004005000001002003004005000001002003004 29 "" 16384 8248
#last_grid gridSmall52x45501 runSmall52x45501

namespace Small52x45501
def rule := Lift.literal 51 [4, 10, 16, 22, 28, 36, 37, 40, 44, 46, 47, 48, 50]
def split : Second.Split 4 := ⟨0,1,4,1,1,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(11,-21),.east⟩
def schedule := 0x5000001000000000001000001002003000001002000000001002003004005006007000001002003004005000001002003004005000001002003004005000001002003004005000001002003004

theorem valid : Carrier.Law rule 52 schedule :=
  Lift.checked (k:=51) (rs:=[4, 10, 16, 22, 28, 36, 37, 40, 44, 46, 47, 48, 50]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 4 rule :=
  Lift.compatible (k:=51) (rs:=[4, 10, 16, 22, 28, 36, 37, 40, 44, 46, 47, 48, 50]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 52 schedule 8248 (start 29) gridSmall52x45501 := runSmall52x45501

theorem grid : Lift.gate 52 24 29 frame split 45850
    (Carrier.stop 52 schedule gridSmall52x45501) = true := by decide +kernel

theorem entered : Lift.Entry rule 45850 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 45850 (Lift.period 4) = turns split :=
  Lift.order (m:=4) (d:=split) (F:=frame) (w:=rule) (T:=45850) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (45850+i)) 412 (2,-2) :=
  Lift.carried (m:=4) (d:=split) (F:=frame) (w:=rule) (T:=45850) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 45850 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small52x45501
