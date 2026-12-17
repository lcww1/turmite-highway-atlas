import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall64x18234 64 0x1000000000001002000000000001000000001000001000000001000000001000000001002003004005000001002003004005006000001002003004005006000001002003004005006000001002003004005006000001002003004005 26 "" 16384 3551
#last_grid gridSmall64x18234 runSmall64x18234

namespace Small64x18234
def rule := Lift.literal 63 [5, 12, 19, 26, 33, 39, 40, 42, 43, 45, 46, 48, 50, 51, 53, 54, 55, 58, 59, 60, 62, 63]
def split : Second.Split 5 := ⟨2,3,1,0,0,4,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-14,-15),.south⟩
def schedule := 0x1000000000001002000000000001000000001000001000000001000000001000000001002003004005000001002003004005006000001002003004005006000001002003004005006000001002003004005006000001002003004005

theorem valid : Carrier.Law rule 64 schedule :=
  Lift.checked (k:=63) (rs:=[5, 12, 19, 26, 33, 39, 40, 42, 43, 45, 46, 48, 50, 51, 53, 54, 55, 58, 59, 60, 62, 63]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 5 rule :=
  Lift.compatible (k:=63) (rs:=[5, 12, 19, 26, 33, 39, 40, 42, 43, 45, 46, 48, 50, 51, 53, 54, 55, 58, 59, 60, 62, 63]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 64 schedule 3551 (start 26) gridSmall64x18234 := runSmall64x18234

theorem grid : Lift.gate 64 13 26 frame split 18587
    (Carrier.stop 64 schedule gridSmall64x18234) = true := by decide +kernel

theorem entered : Lift.Entry rule 18587 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 18587 (Lift.period 5) = turns split :=
  Lift.order (m:=5) (d:=split) (F:=frame) (w:=rule) (T:=18587) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (18587+i)) 492 (-2,-2) :=
  Lift.carried (m:=5) (d:=split) (F:=frame) (w:=rule) (T:=18587) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 18587 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small64x18234
