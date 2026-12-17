import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall62x66270 62 0x6000000000001002000000001000001000001000000001002003000000001002003004005006007008000001002003004005006000001002003004005006000001002003004005006000001002003004005006000001002003004005 24 "" 16384 11400
#last_grid gridSmall62x66270 runSmall62x66270

namespace Small62x66270
def rule := Lift.literal 61 [5, 12, 19, 26, 33, 42, 43, 47, 48, 50, 52, 54, 55, 58, 59, 60]
def split : Second.Split 5 := ⟨1,2,5,1,1,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(36,31),.north⟩
def schedule := 0x6000000000001002000000001000001000001000000001002003000000001002003004005006007008000001002003004005006000001002003004005006000001002003004005006000001002003004005006000001002003004005

theorem valid : Carrier.Law rule 62 schedule :=
  Lift.checked (k:=61) (rs:=[5, 12, 19, 26, 33, 42, 43, 47, 48, 50, 52, 54, 55, 58, 59, 60]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 5 rule :=
  Lift.compatible (k:=61) (rs:=[5, 12, 19, 26, 33, 42, 43, 47, 48, 50, 52, 54, 55, 58, 59, 60]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 62 schedule 11400 (start 24) gridSmall62x66270 := runSmall62x66270

theorem grid : Lift.gate 62 24 24 frame split 66651
    (Carrier.stop 62 schedule gridSmall62x66270) = true := by decide +kernel

theorem entered : Lift.Entry rule 66651 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 66651 (Lift.period 5) = turns split :=
  Lift.order (m:=5) (d:=split) (F:=frame) (w:=rule) (T:=66651) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (66651+i)) 492 (2,2) :=
  Lift.carried (m:=5) (d:=split) (F:=frame) (w:=rule) (T:=66651) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 66651 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small62x66270
