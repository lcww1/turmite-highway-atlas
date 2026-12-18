import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runBound148 202 0x900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f05005105205305405505605705805905a05b05c05d05e05f06006106206306406506606706806906a06b06c06d06e06f070071000001002003004005006007008009000000001000001002000001000001000000000000001002003004000000001002003004005000001000000000001002003004005006007008000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008 16 "" 16384 2200
#last_grid gridBound148 runBound148

namespace Bound148
def rule := Lift.literal 201 [8, 18, 28, 38, 48, 57, 58, 59, 61, 67, 68, 73, 74, 75, 76, 78, 80, 83, 85, 86, 96]
def split : Second.Split 8 := ⟨3,4,4,2,2,4,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-3,-14),.south⟩
def schedule := 0x900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f05005105205305405505605705805905a05b05c05d05e05f06006106206306406506606706806906a06b06c06d06e06f070071000001002003004005006007008009000000001000001002000001000001000000000000001002003004000000001002003004005000001000000000001002003004005006007008000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008

theorem valid : Carrier.Law rule 202 schedule :=
  Lift.checked (k:=201) (rs:=[8, 18, 28, 38, 48, 57, 58, 59, 61, 67, 68, 73, 74, 75, 76, 78, 80, 83, 85, 86, 96]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 8 rule :=
  Lift.compatible (k:=201) (rs:=[8, 18, 28, 38, 48, 57, 58, 59, 61, 67, 68, 73, 74, 75, 76, 78, 80, 83, 85, 86, 96]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 202 schedule 2200 (start 16) gridBound148 := runBound148

theorem grid : Lift.gate 202 14 16 frame split 18093
    (Carrier.stop 202 schedule gridBound148) = true := by decide +kernel

theorem entered : Lift.Entry rule 18093 frame split :=
  Lift.gate_entry valid blank_chain grid

open Balance Reachability

theorem mass : Balance.test ⟨-12,-16,30,28⟩ 101 16 18093
    (Carrier.stop 202 schedule gridBound148) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 18093 ≤ 101 :=
  Balance.measured valid blank_chain mass p

theorem initial : Completion.check (Completion.make rule 101 (by decide) 0 .left) = true :=
  by decide +kernel

theorem every (M : Nat) (h : 101 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 18093 frame ∧
      Highway (fun i => orbit v (18093+i)) (Lift.period 8) (twice frame.unit) :=
  Completion.every (B:=101) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) initial M h

#print axioms bounded
#print axioms every
end Bound148
