import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall88x101427 88 0x900000100000100000000100200000100200300000100000100000000000000000100000100000100000000100200300400500600700800900a000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008 33 "" 16384 15989
#last_grid gridSmall88x101427 runSmall88x101427

namespace Small88x101427
def rule := Lift.literal 87 [8, 18, 28, 38, 48, 59, 60, 62, 64, 66, 67, 68, 69, 70, 72, 74, 78, 81, 82, 84, 86]
def split : Second.Split 8 := ⟨2,4,5,3,2,3,rfl,rfl,rfl⟩
def frame : Frame := ⟨(22,-2),.east⟩
def schedule := 0x900000100000100000000100200000100200300000100000100000000000000000100000100000100000000100200300400500600700800900a000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008

theorem valid : Carrier.Law rule 88 schedule :=
  Lift.checked (k:=87) (rs:=[8, 18, 28, 38, 48, 59, 60, 62, 64, 66, 67, 68, 69, 70, 72, 74, 78, 81, 82, 84, 86]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 8 rule :=
  Lift.compatible (k:=87) (rs:=[8, 18, 28, 38, 48, 59, 60, 62, 64, 66, 67, 68, 69, 70, 72, 74, 78, 81, 82, 84, 86]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 88 schedule 15989 (start 33) gridSmall88x101427 := runSmall88x101427

theorem grid : Lift.gate 88 43 33 frame split 102052
    (Carrier.stop 88 schedule gridSmall88x101427) = true := by decide +kernel

theorem entered : Lift.Entry rule 102052 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 102052 (Lift.period 8) = turns split :=
  Lift.order (m:=8) (d:=split) (F:=frame) (w:=rule) (T:=102052) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (102052+i)) 732 (2,-2) :=
  Lift.carried (m:=8) (d:=split) (F:=frame) (w:=rule) (T:=102052) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 102052 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small88x101427
