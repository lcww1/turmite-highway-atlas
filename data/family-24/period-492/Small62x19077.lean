import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall62x19077 62 0x6000000001000001000000001000000000000000001000001002003000001002000001002003004005000001002003004005006000001002003004005006000001002003004005006000001002003004005006000001002003004005 19 "" 16384 3229
#last_grid gridSmall62x19077 runSmall62x19077

namespace Small62x19077
def rule := Lift.literal 61 [5, 12, 19, 26, 33, 39, 42, 46, 48, 49, 50, 51, 52, 54, 55, 57, 59, 60]
def split : Second.Split 5 := ⟨1,3,3,1,0,2,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-13,-1),.west⟩
def schedule := 0x6000000001000001000000001000000000000000001000001002003000001002000001002003004005000001002003004005006000001002003004005006000001002003004005006000001002003004005006000001002003004005

theorem valid : Carrier.Law rule 62 schedule :=
  Lift.checked (k:=61) (rs:=[5, 12, 19, 26, 33, 39, 42, 46, 48, 49, 50, 51, 52, 54, 55, 57, 59, 60]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 5 rule :=
  Lift.compatible (k:=61) (rs:=[5, 12, 19, 26, 33, 39, 42, 46, 48, 49, 50, 51, 52, 54, 55, 57, 59, 60]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 62 schedule 3229 (start 19) gridSmall62x19077 := runSmall62x19077

theorem grid : Lift.gate 62 32 19 frame split 19434
    (Carrier.stop 62 schedule gridSmall62x19077) = true := by decide +kernel

theorem entered : Lift.Entry rule 19434 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 19434 (Lift.period 5) = turns split :=
  Lift.order (m:=5) (d:=split) (F:=frame) (w:=rule) (T:=19434) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (19434+i)) 492 (-2,2) :=
  Lift.carried (m:=5) (d:=split) (F:=frame) (w:=rule) (T:=19434) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 19434 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small62x19077
