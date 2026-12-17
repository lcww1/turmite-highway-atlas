import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runBound29 144 0x600700800900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f00000100200300400500000000100200000000100000000100000100000000000100200000100000100200300400500600700800900a000001002003004005006000001002003004005006000001002003004005006000001002003004005006000001002003004005 23 "" 16384 3283
#last_grid gridBound29 runBound29

namespace Bound29
def rule := Lift.literal 143 [5, 12, 19, 26, 33, 44, 46, 49, 50, 51, 53, 55, 56, 58, 59, 62, 63, 69]
def split : Second.Split 5 := ⟨1,3,0,1,0,5,rfl,rfl,rfl⟩
def frame : Frame := ⟨(9,22),.north⟩
def schedule := 0x600700800900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f00000100200300400500000000100200000000100000000100000100000000000100200000100000100200300400500600700800900a000001002003004005006000001002003004005006000001002003004005006000001002003004005006000001002003004005

theorem valid : Carrier.Law rule 144 schedule :=
  Lift.checked (k:=143) (rs:=[5, 12, 19, 26, 33, 44, 46, 49, 50, 51, 53, 55, 56, 58, 59, 62, 63, 69]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 5 rule :=
  Lift.compatible (k:=143) (rs:=[5, 12, 19, 26, 33, 44, 46, 49, 50, 51, 53, 55, 56, 58, 59, 62, 63, 69]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 144 schedule 3283 (start 23) gridBound29 := runBound29

theorem grid : Lift.gate 144 13 23 frame split 21761
    (Carrier.stop 144 schedule gridBound29) = true := by decide +kernel

theorem entered : Lift.Entry rule 21761 frame split :=
  Lift.gate_entry valid blank_chain grid

open Balance Reachability

theorem mass : Balance.test ⟨-19,-12,34,36⟩ 72 23 21761
    (Carrier.stop 144 schedule gridBound29) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 21761 ≤ 72 :=
  Balance.measured valid blank_chain mass p

theorem initial : Completion.check (Completion.make rule 72 (by decide) 0 .left) = true :=
  by decide +kernel

theorem every (M : Nat) (h : 72 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 21761 frame ∧
      Highway (fun i => orbit v (21761+i)) (Lift.period 5) (twice frame.unit) :=
  Completion.every (B:=72) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) initial M h

#print axioms bounded
#print axioms every
end Bound29
