import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall72x22772 72 0x7000000001000000001002003004000000001002000001000001000001002000000001002003000001002003004005006000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006 20 "" 16384 3205
#last_grid gridSmall72x22772 runSmall72x22772

namespace Small72x22772
def rule := Lift.literal 71 [6, 14, 22, 30, 38, 45, 49, 50, 53, 55, 57, 60, 61, 66, 67, 69, 70]
def split : Second.Split 6 := ⟨0,4,5,3,0,1,rfl,rfl,rfl⟩
def frame : Frame := ⟨(11,20),.north⟩
def schedule := 0x7000000001000000001002003004000000001002000001000001000001002000000001002003000001002003004005006000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006

theorem valid : Carrier.Law rule 72 schedule :=
  Lift.checked (k:=71) (rs:=[6, 14, 22, 30, 38, 45, 49, 50, 53, 55, 57, 60, 61, 66, 67, 69, 70]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 6 rule :=
  Lift.compatible (k:=71) (rs:=[6, 14, 22, 30, 38, 45, 49, 50, 53, 55, 57, 60, 61, 66, 67, 69, 70]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 72 schedule 3205 (start 20) gridSmall72x22772 := runSmall72x22772

theorem grid : Lift.gate 72 13 20 frame split 23205
    (Carrier.stop 72 schedule gridSmall72x22772) = true := by decide +kernel

theorem entered : Lift.Entry rule 23205 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 23205 (Lift.period 6) = turns split :=
  Lift.order (m:=6) (d:=split) (F:=frame) (w:=rule) (T:=23205) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (23205+i)) 572 (2,2) :=
  Lift.carried (m:=6) (d:=split) (F:=frame) (w:=rule) (T:=23205) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 23205 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small72x22772
