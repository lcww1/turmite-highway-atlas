import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall88x30786 88 0x900a00000100200000000000000000100200300400500000100000100000100000100000000100200300000100200300400500600700800900a000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008 23 "" 16384 3395
#last_grid gridSmall88x30786 runSmall88x30786

namespace Small88x30786
def rule := Lift.literal 87 [8, 18, 28, 38, 48, 59, 63, 64, 66, 68, 70, 72, 78, 79, 80, 81, 82, 85]
def split : Second.Split 8 := ⟨1,3,7,4,3,1,rfl,rfl,rfl⟩
def frame : Frame := ⟨(13,18),.north⟩
def schedule := 0x900a00000100200000000000000000100200300400500000100000100000100000100000000100200300000100200300400500600700800900a000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008

theorem valid : Carrier.Law rule 88 schedule :=
  Lift.checked (k:=87) (rs:=[8, 18, 28, 38, 48, 59, 63, 64, 66, 68, 70, 72, 78, 79, 80, 81, 82, 85]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 8 rule :=
  Lift.compatible (k:=87) (rs:=[8, 18, 28, 38, 48, 59, 63, 64, 66, 68, 70, 72, 78, 79, 80, 81, 82, 85]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 88 schedule 3395 (start 23) gridSmall88x30786 := runSmall88x30786

theorem grid : Lift.gate 88 13 23 frame split 31345
    (Carrier.stop 88 schedule gridSmall88x30786) = true := by decide +kernel

theorem entered : Lift.Entry rule 31345 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 31345 (Lift.period 8) = turns split :=
  Lift.order (m:=8) (d:=split) (F:=frame) (w:=rule) (T:=31345) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (31345+i)) 732 (2,2) :=
  Lift.carried (m:=8) (d:=split) (F:=frame) (w:=rule) (T:=31345) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 31345 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small88x30786
