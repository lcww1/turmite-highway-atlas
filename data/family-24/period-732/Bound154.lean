import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runBound154 202 0x900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f05005105205305405505605705805905a05b05c05d05e05f06006106206306406506606706806906a06b06c06d06e06f070071000001002003004005006007008009000000001002000000001002000001000001000001000001000000000000001000000000001000000000000000001002003004005006007008000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008 11 "" 16384 4219
#last_grid gridBound154 runBound154

namespace Bound154
def rule := Lift.literal 201 [8, 18, 28, 38, 48, 57, 58, 59, 60, 61, 63, 64, 65, 67, 68, 69, 70, 72, 74, 76, 78, 81, 82, 85, 86, 96]
def split : Second.Split 8 := ⟨2,3,1,3,3,7,rfl,rfl,rfl⟩
def frame : Frame := ⟨(9,21),.west⟩
def schedule := 0x900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f05005105205305405505605705805905a05b05c05d05e05f06006106206306406506606706806906a06b06c06d06e06f070071000001002003004005006007008009000000001002000000001002000001000001000001000001000000000000001000000000001000000000000000001002003004005006007008000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008

theorem valid : Carrier.Law rule 202 schedule :=
  Lift.checked (k:=201) (rs:=[8, 18, 28, 38, 48, 57, 58, 59, 60, 61, 63, 64, 65, 67, 68, 69, 70, 72, 74, 76, 78, 81, 82, 85, 86, 96]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 8 rule :=
  Lift.compatible (k:=201) (rs:=[8, 18, 28, 38, 48, 57, 58, 59, 60, 61, 63, 64, 65, 67, 68, 69, 70, 72, 74, 76, 78, 81, 82, 85, 86, 96]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 202 schedule 4219 (start 11) gridBound154 := runBound154

theorem grid : Lift.gate 202 15 11 frame split 36546
    (Carrier.stop 202 schedule gridBound154) = true := by decide +kernel

theorem entered : Lift.Entry rule 36546 frame split :=
  Lift.gate_entry valid blank_chain grid

open Balance Reachability

theorem mass : Balance.test ⟨-7,-20,38,45⟩ 101 11 36546
    (Carrier.stop 202 schedule gridBound154) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 36546 ≤ 101 :=
  Balance.measured valid blank_chain mass p

theorem initial : Completion.check (Completion.make rule 101 (by decide) 0 .left) = true :=
  by decide +kernel

theorem every (M : Nat) (h : 101 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 36546 frame ∧
      Highway (fun i => orbit v (36546+i)) (Lift.period 8) (twice frame.unit) :=
  Completion.every (B:=101) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) initial M h

#print axioms bounded
#print axioms every
end Bound154
