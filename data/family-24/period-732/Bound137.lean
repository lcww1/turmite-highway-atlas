import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runBound137 218 0x900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f05005105205305405505605705805905a05b05c05d05e05f06006106206306406506606706806906a06b06c06d06e06f07007107207307407507607700000100200300400500600700800900000100200300400500600700800900000100000000000000000100000000100000000000000000100200300000000000100200300400500000100200300400500600700800900a000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008 15 "" 16384 1907
#last_grid gridBound137 runBound137

namespace Bound137
def rule := Lift.literal 217 [8, 18, 28, 38, 48, 59, 65, 66, 67, 71, 72, 73, 74, 75, 77, 78, 80, 81, 82, 83, 84, 86, 96, 106]
def split : Second.Split 8 := ⟨3,5,6,2,1,2,rfl,rfl,rfl⟩
def frame : Frame := ⟨(13,18),.north⟩
def schedule := 0x900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f05005105205305405505605705805905a05b05c05d05e05f06006106206306406506606706806906a06b06c06d06e06f07007107207307407507607700000100200300400500600700800900000100200300400500600700800900000100000000000000000100000000100000000000000000100200300000000000100200300400500000100200300400500600700800900a000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008

theorem valid : Carrier.Law rule 218 schedule :=
  Lift.checked (k:=217) (rs:=[8, 18, 28, 38, 48, 59, 65, 66, 67, 71, 72, 73, 74, 75, 77, 78, 80, 81, 82, 83, 84, 86, 96, 106]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 8 rule :=
  Lift.compatible (k:=217) (rs:=[8, 18, 28, 38, 48, 59, 65, 66, 67, 71, 72, 73, 74, 75, 77, 78, 80, 81, 82, 83, 84, 86, 96, 106]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 218 schedule 1907 (start 15) gridBound137 := runBound137

theorem grid : Lift.gate 218 13 15 frame split 17381
    (Carrier.stop 218 schedule gridBound137) = true := by decide +kernel

theorem entered : Lift.Entry rule 17381 frame split :=
  Lift.gate_entry valid blank_chain grid

open Balance Reachability

theorem mass : Balance.test ⟨-11,-9,28,29⟩ 109 15 17381
    (Carrier.stop 218 schedule gridBound137) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 17381 ≤ 109 :=
  Balance.measured valid blank_chain mass p

theorem initial : Completion.check (Completion.make rule 109 (by decide) 0 .left) = true :=
  by decide +kernel

theorem every (M : Nat) (h : 109 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 17381 frame ∧
      Highway (fun i => orbit v (17381+i)) (Lift.period 8) (twice frame.unit) :=
  Completion.every (B:=109) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) initial M h

#print axioms bounded
#print axioms every
end Bound137
