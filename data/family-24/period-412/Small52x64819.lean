import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall52x64819 52 0x5000000001000001000000001002000001002003004000001002003004005006007000001002003004005000001002003004005000001002003004005000001002003004005000001002003004 47 "" 16384 11486
#last_grid gridSmall52x64819 runSmall52x64819

namespace Small52x64819
def rule := Lift.literal 51 [4, 10, 16, 22, 28, 36, 41, 44, 45, 47, 49, 50]
def split : Second.Split 4 := ⟨0,1,1,1,1,3,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-42,28),.west⟩
def schedule := 0x5000000001000001000000001002000001002003004000001002003004005006007000001002003004005000001002003004005000001002003004005000001002003004005000001002003004

theorem valid : Carrier.Law rule 52 schedule :=
  Lift.checked (k:=51) (rs:=[4, 10, 16, 22, 28, 36, 41, 44, 45, 47, 49, 50]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 4 rule :=
  Lift.compatible (k:=51) (rs:=[4, 10, 16, 22, 28, 36, 41, 44, 45, 47, 49, 50]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 52 schedule 11486 (start 47) gridSmall52x64819 := runSmall52x64819

theorem grid : Lift.gate 52 18 47 frame split 65172
    (Carrier.stop 52 schedule gridSmall52x64819) = true := by decide +kernel

theorem entered : Lift.Entry rule 65172 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 65172 (Lift.period 4) = turns split :=
  Lift.order (m:=4) (d:=split) (F:=frame) (w:=rule) (T:=65172) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (65172+i)) 412 (-2,2) :=
  Lift.carried (m:=4) (d:=split) (F:=frame) (w:=rule) (T:=65172) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 65172 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small52x64819
