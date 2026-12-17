import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall64x29190 64 0x600000000100000100200300400500600700800900a00b00c000000000001002003004000001002003004005000001002003004005006000001002003004005006000001002003004005006000001002003004005006000001002003004005 20 "" 16384 4365
#last_grid gridSmall64x29190 runSmall64x29190

namespace Small64x29190
def rule := Lift.literal 63 [5, 12, 19, 26, 33, 39, 44, 45, 46, 59, 61, 62]
def split : Second.Split 5 := ⟨2,2,1,0,1,4,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-9,25),.west⟩
def schedule := 0x600000000100000100200300400500600700800900a00b00c000000000001002003004000001002003004005000001002003004005006000001002003004005006000001002003004005006000001002003004005006000001002003004005

theorem valid : Carrier.Law rule 64 schedule :=
  Lift.checked (k:=63) (rs:=[5, 12, 19, 26, 33, 39, 44, 45, 46, 59, 61, 62]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 5 rule :=
  Lift.compatible (k:=63) (rs:=[5, 12, 19, 26, 33, 39, 44, 45, 46, 59, 61, 62]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 64 schedule 4365 (start 20) gridSmall64x29190 := runSmall64x29190

theorem grid : Lift.gate 64 15 20 frame split 29550
    (Carrier.stop 64 schedule gridSmall64x29190) = true := by decide +kernel

theorem entered : Lift.Entry rule 29550 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 29550 (Lift.period 5) = turns split :=
  Lift.order (m:=5) (d:=split) (F:=frame) (w:=rule) (T:=29550) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (29550+i)) 492 (-2,2) :=
  Lift.carried (m:=5) (d:=split) (F:=frame) (w:=rule) (T:=29550) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 29550 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small64x29190
