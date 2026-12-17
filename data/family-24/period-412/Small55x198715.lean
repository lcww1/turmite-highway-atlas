import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall55x198715 55 0x5006000000001000000001000000000001002003000000000001002000001000001002003004000001002003004005000001002003004005000001002003004005000001002003004005000001002003004 47 "" 16384 49462
#last_grid gridSmall55x198715 runSmall55x198715

namespace Small55x198715
def rule := Lift.literal 54 [4, 10, 16, 22, 28, 33, 35, 38, 39, 40, 44, 45, 46, 48, 49, 51, 52]
def split : Second.Split 4 := ⟨0,1,4,1,1,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(23,-51),.east⟩
def schedule := 0x5006000000001000000001000000000001002003000000000001002000001000001002003004000001002003004005000001002003004005000001002003004005000001002003004005000001002003004

theorem valid : Carrier.Law rule 55 schedule :=
  Lift.checked (k:=54) (rs:=[4, 10, 16, 22, 28, 33, 35, 38, 39, 40, 44, 45, 46, 48, 49, 51, 52]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 4 rule :=
  Lift.compatible (k:=54) (rs:=[4, 10, 16, 22, 28, 33, 35, 38, 39, 40, 44, 45, 46, 48, 49, 51, 52]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 55 schedule 49462 (start 47) gridSmall55x198715 := runSmall55x198715

theorem grid : Lift.gate 55 14 47 frame split 198806
    (Carrier.stop 55 schedule gridSmall55x198715) = true := by decide +kernel

theorem entered : Lift.Entry rule 198806 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 198806 (Lift.period 4) = turns split :=
  Lift.order (m:=4) (d:=split) (F:=frame) (w:=rule) (T:=198806) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (198806+i)) 412 (2,-2) :=
  Lift.carried (m:=4) (d:=split) (F:=frame) (w:=rule) (T:=198806) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 198806 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small55x198715
