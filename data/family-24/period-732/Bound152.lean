import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runBound152 186 0x900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f05005105205305405505605705805905a05b05c05d05e05f06006106206306406506606706806906a000000001000000000001002003004005006007000000000000000000000000001002003004000000001000000000001002003004005006007008000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008 11 "" 16384 1397
#last_grid gridBound152 runBound152

namespace Bound152
def rule := Lift.literal 185 [8, 18, 28, 38, 48, 57, 58, 59, 61, 62, 67, 68, 69, 70, 71, 72, 73, 74, 82, 83, 84, 86, 87]
def split : Second.Split 8 := ⟨2,2,8,3,4,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(0,-17),.south⟩
def schedule := 0x900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f05005105205305405505605705805905a05b05c05d05e05f06006106206306406506606706806906a000000001000000000001002003004005006007000000000000000000000000001002003004000000001000000000001002003004005006007008000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008

theorem valid : Carrier.Law rule 186 schedule :=
  Lift.checked (k:=185) (rs:=[8, 18, 28, 38, 48, 57, 58, 59, 61, 62, 67, 68, 69, 70, 71, 72, 73, 74, 82, 83, 84, 86, 87]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 8 rule :=
  Lift.compatible (k:=185) (rs:=[8, 18, 28, 38, 48, 57, 58, 59, 61, 62, 67, 68, 69, 70, 71, 72, 73, 74, 82, 83, 84, 86, 87]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 186 schedule 1397 (start 11) gridBound152 := runBound152

theorem grid : Lift.gate 186 13 11 frame split 12199
    (Carrier.stop 186 schedule gridBound152) = true := by decide +kernel

theorem entered : Lift.Entry rule 12199 frame split :=
  Lift.gate_entry valid blank_chain grid

open Balance Reachability

theorem mass : Balance.test ⟨-7,-18,21,26⟩ 93 11 12199
    (Carrier.stop 186 schedule gridBound152) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 12199 ≤ 93 :=
  Balance.measured valid blank_chain mass p

theorem initial : Completion.check (Completion.make rule 93 (by decide) 0 .left) = true :=
  by decide +kernel

theorem every (M : Nat) (h : 93 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 12199 frame ∧
      Highway (fun i => orbit v (12199+i)) (Lift.period 8) (twice frame.unit) :=
  Completion.every (B:=93) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) initial M h

#print axioms bounded
#print axioms every
end Bound152
