import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall53x73676 53 0x1002000001000000000001000001002000001002003004005006007008009000001002003004005000001002003004005000001002003004005000001002003004005000001002003004 33 "" 16384 14688
#last_grid gridSmall53x73676 runSmall53x73676

namespace Small53x73676
def rule := Lift.literal 52 [4, 10, 16, 22, 28, 38, 41, 43, 44, 45, 47, 50, 51, 52]
def split : Second.Split 4 := ⟨1,1,0,0,1,4,rfl,rfl,rfl⟩
def frame : Frame := ⟨(25,-25),.east⟩
def schedule := 0x1002000001000000000001000001002000001002003004005006007008009000001002003004005000001002003004005000001002003004005000001002003004005000001002003004

theorem valid : Carrier.Law rule 53 schedule :=
  Lift.checked (k:=52) (rs:=[4, 10, 16, 22, 28, 38, 41, 43, 44, 45, 47, 50, 51, 52]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 4 rule :=
  Lift.compatible (k:=52) (rs:=[4, 10, 16, 22, 28, 38, 41, 43, 44, 45, 47, 50, 51, 52]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 53 schedule 14688 (start 33) gridSmall53x73676 := runSmall53x73676

theorem grid : Lift.gate 53 24 33 frame split 73986
    (Carrier.stop 53 schedule gridSmall53x73676) = true := by decide +kernel

theorem entered : Lift.Entry rule 73986 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 73986 (Lift.period 4) = turns split :=
  Lift.order (m:=4) (d:=split) (F:=frame) (w:=rule) (T:=73986) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (73986+i)) 412 (2,-2) :=
  Lift.carried (m:=4) (d:=split) (F:=frame) (w:=rule) (T:=73986) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 73986 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small53x73676
