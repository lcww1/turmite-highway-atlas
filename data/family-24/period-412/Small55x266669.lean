import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall55x266669 55 0x5006007000001002000001002000000000001002003004005006007000000001002003004005000001002003004005000001002003004005000001002003004005000001002003004005000001002003004 63 "" 16384 50341
#last_grid gridSmall55x266669 runSmall55x266669

namespace Small55x266669
def rule := Lift.literal 54 [4, 10, 16, 22, 28, 34, 35, 43, 44, 45, 48, 51]
def split : Second.Split 4 := ⟨0,2,0,1,0,4,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-43,-25),.west⟩
def schedule := 0x5006007000001002000001002000000000001002003004005006007000000001002003004005000001002003004005000001002003004005000001002003004005000001002003004005000001002003004

theorem valid : Carrier.Law rule 55 schedule :=
  Lift.checked (k:=54) (rs:=[4, 10, 16, 22, 28, 34, 35, 43, 44, 45, 48, 51]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 4 rule :=
  Lift.compatible (k:=54) (rs:=[4, 10, 16, 22, 28, 34, 35, 43, 44, 45, 48, 51]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 55 schedule 50341 (start 63) gridSmall55x266669 := runSmall55x266669

theorem grid : Lift.gate 55 91 63 frame split 266986
    (Carrier.stop 55 schedule gridSmall55x266669) = true := by decide +kernel

theorem entered : Lift.Entry rule 266986 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 266986 (Lift.period 4) = turns split :=
  Lift.order (m:=4) (d:=split) (F:=frame) (w:=rule) (T:=266986) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (266986+i)) 412 (-2,2) :=
  Lift.carried (m:=4) (d:=split) (F:=frame) (w:=rule) (T:=266986) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 266986 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small55x266669
