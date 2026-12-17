import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall53x636001 53 0x1002000001000001000000000000000000000000001002003000001002003004005000001002003004005000001002003004005000001002003004005000001002003004005000001002003004 56 "" 16384 169436
#last_grid gridSmall53x636001 runSmall53x636001

namespace Small53x636001
def rule := Lift.literal 52 [4, 10, 16, 22, 28, 34, 38, 39, 40, 41, 42, 43, 44, 45, 47, 49, 52]
def split : Second.Split 4 := ⟨0,0,2,1,2,2,rfl,rfl,rfl⟩
def frame : Frame := ⟨(75,-39),.east⟩
def schedule := 0x1002000001000001000000000000000000000000001002003000001002003004005000001002003004005000001002003004005000001002003004005000001002003004005000001002003004

theorem valid : Carrier.Law rule 53 schedule :=
  Lift.checked (k:=52) (rs:=[4, 10, 16, 22, 28, 34, 38, 39, 40, 41, 42, 43, 44, 45, 47, 49, 52]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 4 rule :=
  Lift.compatible (k:=52) (rs:=[4, 10, 16, 22, 28, 34, 38, 39, 40, 41, 42, 43, 44, 45, 47, 49, 52]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 53 schedule 169436 (start 56) gridSmall53x636001 := runSmall53x636001

theorem grid : Lift.gate 53 46 56 frame split 636466
    (Carrier.stop 53 schedule gridSmall53x636001) = true := by decide +kernel

theorem entered : Lift.Entry rule 636466 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 636466 (Lift.period 4) = turns split :=
  Lift.order (m:=4) (d:=split) (F:=frame) (w:=rule) (T:=636466) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (636466+i)) 412 (2,-2) :=
  Lift.carried (m:=4) (d:=split) (F:=frame) (w:=rule) (T:=636466) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 636466 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small53x636001
