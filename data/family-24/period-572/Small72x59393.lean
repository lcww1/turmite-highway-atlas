import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall72x59393 72 0x700000100200300000100000100000100000000100200000000000100000000100000100200300400500600700800900a000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006 31 "" 16384 9301
#last_grid gridSmall72x59393 runSmall72x59393

namespace Small72x59393
def rule := Lift.literal 71 [6, 14, 22, 30, 38, 49, 51, 52, 54, 55, 56, 59, 60, 62, 64, 66, 70]
def split : Second.Split 6 := ⟨2,0,4,1,4,2,rfl,rfl,rfl⟩
def frame : Frame := ⟨(8,-30),.east⟩
def schedule := 0x700000100200300000100000100000100000000100200000000000100000000100000100200300400500600700800900a000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006

theorem valid : Carrier.Law rule 72 schedule :=
  Lift.checked (k:=71) (rs:=[6, 14, 22, 30, 38, 49, 51, 52, 54, 55, 56, 59, 60, 62, 64, 66, 70]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 6 rule :=
  Lift.compatible (k:=71) (rs:=[6, 14, 22, 30, 38, 49, 51, 52, 54, 55, 56, 59, 60, 62, 64, 66, 70]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 72 schedule 9301 (start 31) gridSmall72x59393 := runSmall72x59393

theorem grid : Lift.gate 72 15 31 frame split 59832
    (Carrier.stop 72 schedule gridSmall72x59393) = true := by decide +kernel

theorem entered : Lift.Entry rule 59832 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 59832 (Lift.period 6) = turns split :=
  Lift.order (m:=6) (d:=split) (F:=frame) (w:=rule) (T:=59832) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (59832+i)) 572 (2,-2) :=
  Lift.carried (m:=6) (d:=split) (F:=frame) (w:=rule) (T:=59832) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 59832 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small72x59393
