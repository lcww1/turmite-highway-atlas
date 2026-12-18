import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall88x32617 88 0x900a00b00c00d00000100000100000100200000100200300000000000000100000100000100000100200300400500600700800900a00b00c00d000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008 19 "" 16384 3716
#last_grid gridSmall88x32617 runSmall88x32617

namespace Small88x32617
def rule := Lift.literal 87 [8, 18, 28, 38, 48, 62, 64, 66, 68, 69, 70, 71, 75, 78, 80, 82]
def split : Second.Split 8 := ⟨0,5,4,5,1,4,rfl,rfl,rfl⟩
def frame : Frame := ⟨(19,-13),.east⟩
def schedule := 0x900a00b00c00d00000100000100000100200000100200300000000000000100000100000100000100200300400500600700800900a00b00c00d000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008

theorem valid : Carrier.Law rule 88 schedule :=
  Lift.checked (k:=87) (rs:=[8, 18, 28, 38, 48, 62, 64, 66, 68, 69, 70, 71, 75, 78, 80, 82]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 8 rule :=
  Lift.compatible (k:=87) (rs:=[8, 18, 28, 38, 48, 62, 64, 66, 68, 69, 70, 71, 75, 78, 80, 82]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 88 schedule 3716 (start 19) gridSmall88x32617 := runSmall88x32617

theorem grid : Lift.gate 88 15 19 frame split 33218
    (Carrier.stop 88 schedule gridSmall88x32617) = true := by decide +kernel

theorem entered : Lift.Entry rule 33218 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 33218 (Lift.period 8) = turns split :=
  Lift.order (m:=8) (d:=split) (F:=frame) (w:=rule) (T:=33218) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (33218+i)) 732 (2,-2) :=
  Lift.carried (m:=8) (d:=split) (F:=frame) (w:=rule) (T:=33218) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 33218 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small88x32617
