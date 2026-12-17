import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall64x8443 64 0x6000000001002003000001002000000001002000000000001002000000001002003000001002003004005006000001002003004005006000001002003004005006000001002003004005006000001002003004005006000001002003004005 16 "" 16384 1232
#last_grid gridSmall64x8443 runSmall64x8443

namespace Small64x8443
def rule := Lift.literal 63 [5, 12, 19, 26, 33, 40, 44, 45, 48, 49, 50, 53, 54, 57, 61, 62]
def split : Second.Split 5 := ⟨0,0,4,2,3,1,rfl,rfl,rfl⟩
def frame : Frame := ⟨(9,-11),.east⟩
def schedule := 0x6000000001002003000001002000000001002000000000001002000000001002003000001002003004005006000001002003004005006000001002003004005006000001002003004005006000001002003004005006000001002003004005

theorem valid : Carrier.Law rule 64 schedule :=
  Lift.checked (k:=63) (rs:=[5, 12, 19, 26, 33, 40, 44, 45, 48, 49, 50, 53, 54, 57, 61, 62]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 5 rule :=
  Lift.compatible (k:=63) (rs:=[5, 12, 19, 26, 33, 40, 44, 45, 48, 49, 50, 53, 54, 57, 61, 62]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 64 schedule 1232 (start 16) gridSmall64x8443 := runSmall64x8443

theorem grid : Lift.gate 64 15 16 frame split 8830
    (Carrier.stop 64 schedule gridSmall64x8443) = true := by decide +kernel

theorem entered : Lift.Entry rule 8830 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 8830 (Lift.period 5) = turns split :=
  Lift.order (m:=5) (d:=split) (F:=frame) (w:=rule) (T:=8830) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (8830+i)) 492 (2,-2) :=
  Lift.carried (m:=5) (d:=split) (F:=frame) (w:=rule) (T:=8830) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 8830 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small64x8443
