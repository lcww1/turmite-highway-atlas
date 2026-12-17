import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runBound07 142 0x600700800900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f000001002003004005000001000000000001000000000001000001000001002000000000000001002000001002003004005006000001002003004005006000001002003004005006000001002003004005006000001002003004005006000001002003004005 14 "" 16384 2039
#last_grid gridBound07 runBound07

namespace Bound07
def rule := Lift.literal 141 [5, 12, 19, 26, 33, 40, 43, 44, 45, 46, 49, 51, 53, 54, 55, 57, 58, 59, 61, 67]
def split : Second.Split 5 := ⟨0,1,1,2,2,4,rfl,rfl,rfl⟩
def frame : Frame := ⟨(22,-12),.east⟩
def schedule := 0x600700800900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f000001002003004005000001000000000001000000000001000001000001002000000000000001002000001002003004005006000001002003004005006000001002003004005006000001002003004005006000001002003004005006000001002003004005

theorem valid : Carrier.Law rule 142 schedule :=
  Lift.checked (k:=141) (rs:=[5, 12, 19, 26, 33, 40, 43, 44, 45, 46, 49, 51, 53, 54, 55, 57, 58, 59, 61, 67]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 5 rule :=
  Lift.compatible (k:=141) (rs:=[5, 12, 19, 26, 33, 40, 43, 44, 45, 46, 49, 51, 53, 54, 55, 57, 58, 59, 61, 67]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 142 schedule 2039 (start 14) gridBound07 := runBound07

theorem grid : Lift.gate 142 15 14 frame split 14288
    (Carrier.stop 142 schedule gridBound07) = true := by decide +kernel

theorem entered : Lift.Entry rule 14288 frame split :=
  Lift.gate_entry valid blank_chain grid

open Balance Reachability

theorem mass : Balance.test ⟨-10,-15,34,31⟩ 71 14 14288
    (Carrier.stop 142 schedule gridBound07) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 14288 ≤ 71 :=
  Balance.measured valid blank_chain mass p

theorem initial : Completion.check (Completion.make rule 71 (by decide) 0 .left) = true :=
  by decide +kernel

theorem every (M : Nat) (h : 71 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 14288 frame ∧
      Highway (fun i => orbit v (14288+i)) (Lift.period 5) (twice frame.unit) :=
  Completion.every (B:=71) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) initial M h

#print axioms bounded
#print axioms every
end Bound07
