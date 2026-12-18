import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runBound150 194 0x900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f05005105205305405505605705805905a05b05c05d05e05f06006106206306406506606706806900000100200300400500600700800900a00b000000001000001000001000000001000001000001000000000001002003004005006007000001002000001002003004005006007008000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008 21 "" 16384 1823
#last_grid gridBound150 runBound150

namespace Bound150
def rule := Lift.literal 193 [8, 18, 28, 38, 48, 57, 60, 68, 69, 70, 72, 74, 76, 77, 79, 81, 83, 84, 96]
def split : Second.Split 8 := ⟨3,4,2,2,2,6,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-6,-11),.south⟩
def schedule := 0x900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f05005105205305405505605705805905a05b05c05d05e05f06006106206306406506606706806900000100200300400500600700800900a00b000000001000001000001000000001000001000001000000000001002003004005006007000001002000001002003004005006007008000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008

theorem valid : Carrier.Law rule 194 schedule :=
  Lift.checked (k:=193) (rs:=[8, 18, 28, 38, 48, 57, 60, 68, 69, 70, 72, 74, 76, 77, 79, 81, 83, 84, 96]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 8 rule :=
  Lift.compatible (k:=193) (rs:=[8, 18, 28, 38, 48, 57, 60, 68, 69, 70, 72, 74, 76, 77, 79, 81, 83, 84, 96]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 194 schedule 1823 (start 21) gridBound150 := runBound150

theorem grid : Lift.gate 194 13 21 frame split 17795
    (Carrier.stop 194 schedule gridBound150) = true := by decide +kernel

theorem entered : Lift.Entry rule 17795 frame split :=
  Lift.gate_entry valid blank_chain grid

open Balance Reachability

theorem mass : Balance.test ⟨-17,-12,33,26⟩ 97 21 17795
    (Carrier.stop 194 schedule gridBound150) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 17795 ≤ 97 :=
  Balance.measured valid blank_chain mass p

theorem initial : Completion.check (Completion.make rule 97 (by decide) 0 .left) = true :=
  by decide +kernel

theorem every (M : Nat) (h : 97 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 17795 frame ∧
      Highway (fun i => orbit v (17795+i)) (Lift.period 8) (twice frame.unit) :=
  Completion.every (B:=97) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) initial M h

#print axioms bounded
#print axioms every
end Bound150
