import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runBound49 228 0x800900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f05005105205305405505605705805905a05b05c05d05e05f06006106206306406506606706806906a06b06c06d06e06f07007107207307407507607707807907a07b07c07d07e07f00000100200300400500600700800000100200300400500600700800000100200300400500600700000100000000000000100000000000100200000000000000100000100000100200000000100200300000100200300400500600700800900a000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007 31 "" 16384 7232
#last_grid gridBound49 runBound49

namespace Bound49
def rule := Lift.literal 227 [7, 16, 25, 34, 43, 54, 58, 59, 62, 64, 66, 67, 68, 69, 72, 73, 74, 76, 77, 78, 79, 81, 89, 98, 107]
def split : Second.Split 7 := ⟨3,5,6,1,0,1,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-26,26),.west⟩
def schedule := 0x800900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f05005105205305405505605705805905a05b05c05d05e05f06006106206306406506606706806906a06b06c06d06e06f07007107207307407507607707807907a07b07c07d07e07f00000100200300400500600700800000100200300400500600700800000100200300400500600700000100000000000000100000000000100200000000000000100000100000100200000000100200300000100200300400500600700800900a000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007

theorem valid : Carrier.Law rule 228 schedule :=
  Lift.checked (k:=227) (rs:=[7, 16, 25, 34, 43, 54, 58, 59, 62, 64, 66, 67, 68, 69, 72, 73, 74, 76, 77, 78, 79, 81, 89, 98, 107]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 7 rule :=
  Lift.compatible (k:=227) (rs:=[7, 16, 25, 34, 43, 54, 58, 59, 62, 64, 66, 67, 68, 69, 72, 73, 74, 76, 77, 78, 79, 81, 89, 98, 107]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 228 schedule 7232 (start 31) gridBound49 := runBound49

theorem grid : Lift.gate 228 15 31 frame split 52192
    (Carrier.stop 228 schedule gridBound49) = true := by decide +kernel

theorem entered : Lift.Entry rule 52192 frame split :=
  Lift.gate_entry valid blank_chain grid

open Balance Reachability

theorem mass : Balance.test ⟨-27,-17,45,47⟩ 114 31 52192
    (Carrier.stop 228 schedule gridBound49) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 52192 ≤ 114 :=
  Balance.measured valid blank_chain mass p

theorem initial : Completion.check (Completion.make rule 114 (by decide) 0 .left) = true :=
  by decide +kernel

theorem every (M : Nat) (h : 114 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 52192 frame ∧
      Highway (fun i => orbit v (52192+i)) (Lift.period 7) (twice frame.unit) :=
  Completion.every (B:=114) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) initial M h

#print axioms bounded
#print axioms every
end Bound49
