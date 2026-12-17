import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runBound11 164 0x600700800900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f05005105205305405505605705805905a05b05c000001002003004005006000001002003004005006007000000000001000000001000001002003004005006000001000001000000000000001002003004005006000001002003004005006000001002003004005006000001002003004005006000001002003004005006000001002003004005 32 "" 16384 4199
#last_grid gridBound11 runBound11

namespace Bound11
def rule := Lift.literal 163 [5, 12, 19, 26, 33, 40, 41, 42, 43, 45, 47, 54, 56, 57, 59, 60, 61, 69, 76]
def split : Second.Split 5 := ⟨0,1,5,2,2,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-27,-13),.west⟩
def schedule := 0x600700800900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f05005105205305405505605705805905a05b05c000001002003004005006000001002003004005006007000000000001000000001000001002003004005006000001000001000000000000001002003004005006000001002003004005006000001002003004005006000001002003004005006000001002003004005006000001002003004005

theorem valid : Carrier.Law rule 164 schedule :=
  Lift.checked (k:=163) (rs:=[5, 12, 19, 26, 33, 40, 41, 42, 43, 45, 47, 54, 56, 57, 59, 60, 61, 69, 76]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 5 rule :=
  Lift.compatible (k:=163) (rs:=[5, 12, 19, 26, 33, 40, 41, 42, 43, 45, 47, 54, 56, 57, 59, 60, 61, 69, 76]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 164 schedule 4199 (start 32) gridBound11 := runBound11

theorem grid : Lift.gate 164 43 32 frame split 28386
    (Carrier.stop 164 schedule gridBound11) = true := by decide +kernel

theorem entered : Lift.Entry rule 28386 frame split :=
  Lift.gate_entry valid blank_chain grid

open Balance Reachability

theorem mass : Balance.test ⟨-28,-37,50,56⟩ 82 32 28386
    (Carrier.stop 164 schedule gridBound11) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 28386 ≤ 82 :=
  Balance.measured valid blank_chain mass p

theorem initial : Completion.check (Completion.make rule 82 (by decide) 0 .left) = true :=
  by decide +kernel

theorem every (M : Nat) (h : 82 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 28386 frame ∧
      Highway (fun i => orbit v (28386+i)) (Lift.period 5) (twice frame.unit) :=
  Completion.every (B:=82) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) initial M h

#print axioms bounded
#print axioms every
end Bound11
