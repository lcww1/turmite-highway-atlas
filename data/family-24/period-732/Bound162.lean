import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runBound162 188 0x900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f05005105205305405505605705805905a05b05c05d05e05f06006106206306406506606706806906a06b06c000001002003004000001002000001002000001002003000000001000000001002000000000001000001000000000001002003004005006007008000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008 15 "" 16384 1715
#last_grid gridBound162 runBound162

namespace Bound162
def rule := Lift.literal 187 [8, 18, 28, 38, 48, 57, 58, 59, 61, 63, 64, 65, 68, 69, 71, 72, 76, 79, 82, 87]
def split : Second.Split 8 := ⟨3,2,8,2,4,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(0,-17),.south⟩
def schedule := 0x900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f05005105205305405505605705805905a05b05c05d05e05f06006106206306406506606706806906a06b06c000001002003004000001002000001002000001002003000000001000000001002000000000001000001000000000001002003004005006007008000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008

theorem valid : Carrier.Law rule 188 schedule :=
  Lift.checked (k:=187) (rs:=[8, 18, 28, 38, 48, 57, 58, 59, 61, 63, 64, 65, 68, 69, 71, 72, 76, 79, 82, 87]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 8 rule :=
  Lift.compatible (k:=187) (rs:=[8, 18, 28, 38, 48, 57, 58, 59, 61, 63, 64, 65, 68, 69, 71, 72, 76, 79, 82, 87]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 188 schedule 1715 (start 15) gridBound162 := runBound162

theorem grid : Lift.gate 188 14 15 frame split 14775
    (Carrier.stop 188 schedule gridBound162) = true := by decide +kernel

theorem entered : Lift.Entry rule 14775 frame split :=
  Lift.gate_entry valid blank_chain grid

open Balance Reachability

theorem mass : Balance.test ⟨-11,-19,28,27⟩ 94 15 14775
    (Carrier.stop 188 schedule gridBound162) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 14775 ≤ 94 :=
  Balance.measured valid blank_chain mass p

theorem initial : Completion.check (Completion.make rule 94 (by decide) 0 .left) = true :=
  by decide +kernel

theorem every (M : Nat) (h : 94 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 14775 frame ∧
      Highway (fun i => orbit v (14775+i)) (Lift.period 8) (twice frame.unit) :=
  Completion.every (B:=94) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) initial M h

#print axioms bounded
#print axioms every
end Bound162
