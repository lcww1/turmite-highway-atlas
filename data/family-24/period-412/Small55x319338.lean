import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall55x319338 55 0x500600700800900a00b00c000000001000000000001000000000001002003004005006007008000001002003004005000001002003004005000001002003004005000001002003004005000001002003004 54 "" 16384 66993
#last_grid gridSmall55x319338 runSmall55x319338

namespace Small55x319338
def rule := Lift.literal 54 [4, 10, 16, 22, 28, 37, 38, 39, 41, 42, 43, 45, 46]
def split : Second.Split 4 := ⟨0,1,4,1,1,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-47,11),.west⟩
def schedule := 0x500600700800900a00b00c000000001000000000001000000000001002003004005006007008000001002003004005000001002003004005000001002003004005000001002003004005000001002003004

theorem valid : Carrier.Law rule 55 schedule :=
  Lift.checked (k:=54) (rs:=[4, 10, 16, 22, 28, 37, 38, 39, 41, 42, 43, 45, 46]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 4 rule :=
  Lift.compatible (k:=54) (rs:=[4, 10, 16, 22, 28, 37, 38, 39, 41, 42, 43, 45, 46]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 55 schedule 66993 (start 54) gridSmall55x319338 := runSmall55x319338

theorem grid : Lift.gate 55 67 54 frame split 319462
    (Carrier.stop 55 schedule gridSmall55x319338) = true := by decide +kernel

theorem entered : Lift.Entry rule 319462 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 319462 (Lift.period 4) = turns split :=
  Lift.order (m:=4) (d:=split) (F:=frame) (w:=rule) (T:=319462) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (319462+i)) 412 (-2,2) :=
  Lift.carried (m:=4) (d:=split) (F:=frame) (w:=rule) (T:=319462) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 319462 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small55x319338
