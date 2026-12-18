import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall88x81072 88 0x100000100000000100200300000000100000000100200000000100200300000000100000000100200300400500600700800900a00b000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008 36 "" 16384 9740
#last_grid gridSmall88x81072 runSmall88x81072

namespace Small88x81072
def rule := Lift.literal 87 [8, 18, 28, 38, 48, 60, 61, 63, 64, 68, 69, 72, 73, 75, 76, 80, 81, 83, 85, 86, 87]
def split : Second.Split 8 := ⟨0,6,3,5,0,5,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-25,-2),.south⟩
def schedule := 0x100000100000000100200300000000100000000100200000000100200300000000100000000100200300400500600700800900a00b000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008

theorem valid : Carrier.Law rule 88 schedule :=
  Lift.checked (k:=87) (rs:=[8, 18, 28, 38, 48, 60, 61, 63, 64, 68, 69, 72, 73, 75, 76, 80, 81, 83, 85, 86, 87]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 8 rule :=
  Lift.compatible (k:=87) (rs:=[8, 18, 28, 38, 48, 60, 61, 63, 64, 68, 69, 72, 73, 75, 76, 80, 81, 83, 85, 86, 87]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 88 schedule 9740 (start 36) gridSmall88x81072 := runSmall88x81072

theorem grid : Lift.gate 88 25 36 frame split 81325
    (Carrier.stop 88 schedule gridSmall88x81072) = true := by decide +kernel

theorem entered : Lift.Entry rule 81325 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 81325 (Lift.period 8) = turns split :=
  Lift.order (m:=8) (d:=split) (F:=frame) (w:=rule) (T:=81325) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (81325+i)) 732 (-2,-2) :=
  Lift.carried (m:=8) (d:=split) (F:=frame) (w:=rule) (T:=81325) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 81325 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small88x81072
