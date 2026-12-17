import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall61x126712 61 0x6000001002000001002003004005006000000001002000001002000000001000001002003004005000001002003004005006000001002003004005006000001002003004005006000001002003004005006000001002003004005 31 "" 16384 22856
#last_grid gridSmall61x126712 runSmall61x126712

namespace Small61x126712
def rule := Lift.literal 60 [5, 12, 19, 26, 33, 39, 41, 42, 45, 48, 49, 56, 59]
def split : Second.Split 5 := ⟨1,2,0,1,1,5,rfl,rfl,rfl⟩
def frame : Frame := ⟨(13,-36),.south⟩
def schedule := 0x6000001002000001002003004005006000000001002000001002000000001000001002003004005000001002003004005006000001002003004005006000001002003004005006000001002003004005006000001002003004005

theorem valid : Carrier.Law rule 61 schedule :=
  Lift.checked (k:=60) (rs:=[5, 12, 19, 26, 33, 39, 41, 42, 45, 48, 49, 56, 59]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 5 rule :=
  Lift.compatible (k:=60) (rs:=[5, 12, 19, 26, 33, 39, 41, 42, 45, 48, 49, 56, 59]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 61 schedule 22856 (start 31) gridSmall61x126712 := runSmall61x126712

theorem grid : Lift.gate 61 13 31 frame split 127077
    (Carrier.stop 61 schedule gridSmall61x126712) = true := by decide +kernel

theorem entered : Lift.Entry rule 127077 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 127077 (Lift.period 5) = turns split :=
  Lift.order (m:=5) (d:=split) (F:=frame) (w:=rule) (T:=127077) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (127077+i)) 492 (-2,-2) :=
  Lift.carried (m:=5) (d:=split) (F:=frame) (w:=rule) (T:=127077) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 127077 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small61x126712
