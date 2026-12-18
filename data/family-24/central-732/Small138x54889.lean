import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall138x54889 138 0x1000001002003000001000000001000000000001002000000000000001002000001002003004005006000000000001000001000000001002000001002003004005006007008000001002003004005006007000001002003004000001002000000000001002000001002000001002003004005000000001000000000000000000001002003004005006007000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007 28 "" 16384 9577
#last_grid gridSmall138x54889 runSmall138x54889

namespace Small138x54889
def rule := Lift.literal 137 [7, 16, 25, 34, 43, 51, 52, 53, 54, 55, 56, 58, 59, 65, 68, 71, 72, 73, 76, 81, 89, 98, 101, 102, 104, 106, 107, 108, 115, 118, 119, 120, 121, 124, 125, 126, 128, 129, 131, 135, 137]
def split : Second.Split 7 := ⟨2,1,0,2,4,7,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-1,14),.north⟩
def schedule := 0x1000001002003000001000000001000000000001002000000000000001002000001002003004005006000000000001000001000000001002000001002003004005006007008000001002003004005006007000001002003004000001002000000000001002000001002000001002003004005000000001000000000000000000001002003004005006007000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007

theorem valid : Carrier.Law rule 138 schedule :=
  Lift.checked (k:=137) (rs:=[7, 16, 25, 34, 43, 51, 52, 53, 54, 55, 56, 58, 59, 65, 68, 71, 72, 73, 76, 81, 89, 98, 101, 102, 104, 106, 107, 108, 115, 118, 119, 120, 121, 124, 125, 126, 128, 129, 131, 135, 137]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 7 rule :=
  Lift.compatible (k:=137) (rs:=[7, 16, 25, 34, 43, 51, 52, 53, 54, 55, 56, 58, 59, 65, 68, 71, 72, 73, 76, 81, 89, 98, 101, 102, 104, 106, 107, 108, 115, 118, 119, 120, 121, 124, 125, 126, 128, 129, 131, 135, 137]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 138 schedule 9577 (start 28) gridSmall138x54889 := runSmall138x54889

theorem grid : Lift.gate 138 13 28 frame split 54997
    (Carrier.stop 138 schedule gridSmall138x54889) = true := by decide +kernel

theorem entered : Lift.Entry rule 54997 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 54997 (Lift.period 7) = turns split :=
  Lift.order (m:=7) (d:=split) (F:=frame) (w:=rule) (T:=54997) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (54997+i)) 652 (2,2) :=
  Lift.carried (m:=7) (d:=split) (F:=frame) (w:=rule) (T:=54997) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 54997 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small138x54889
