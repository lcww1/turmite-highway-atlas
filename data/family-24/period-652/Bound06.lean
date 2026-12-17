import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runBound06 224 0x800900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f05005105205305405505605705805905a05b05c05d05e05f06006106206306406506606706806906a06b06c06d06e06f07007107207307407507607707807907a07b00000100200300400500600700800000100200300400500600700800000100200300400500600700000100200300400500000000000000100000000100200300000100200300000100000000000100200000100200300400500600700800900a000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007 16 "" 16384 6125
#last_grid gridBound06 runBound06

namespace Bound06
def rule := Lift.literal 223 [7, 16, 25, 34, 43, 54, 57, 58, 59, 61, 65, 69, 70, 72, 73, 74, 75, 81, 89, 98, 107]
def split : Second.Split 7 := ⟨0,0,6,4,5,1,rfl,rfl,rfl⟩
def frame : Frame := ⟨(1,23),.west⟩
def schedule := 0x800900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f05005105205305405505605705805905a05b05c05d05e05f06006106206306406506606706806906a06b06c06d06e06f07007107207307407507607707807907a07b00000100200300400500600700800000100200300400500600700800000100200300400500600700000100200300400500000000000000100000000100200300000100200300000100000000000100200000100200300400500600700800900a000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007

theorem valid : Carrier.Law rule 224 schedule :=
  Lift.checked (k:=223) (rs:=[7, 16, 25, 34, 43, 54, 57, 58, 59, 61, 65, 69, 70, 72, 73, 74, 75, 81, 89, 98, 107]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 7 rule :=
  Lift.compatible (k:=223) (rs:=[7, 16, 25, 34, 43, 54, 57, 58, 59, 61, 65, 69, 70, 72, 73, 74, 75, 81, 89, 98, 107]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 224 schedule 6125 (start 16) gridBound06 := runBound06

theorem grid : Lift.gate 224 15 16 frame split 44114
    (Carrier.stop 224 schedule gridBound06) = true := by decide +kernel

theorem entered : Lift.Entry rule 44114 frame split :=
  Lift.gate_entry valid blank_chain grid

open Balance Reachability

theorem mass : Balance.test ⟨-12,-20,36,47⟩ 112 16 44114
    (Carrier.stop 224 schedule gridBound06) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 44114 ≤ 112 :=
  Balance.measured valid blank_chain mass p

theorem initial : Completion.check (Completion.make rule 112 (by decide) 0 .left) = true :=
  by decide +kernel

theorem every (M : Nat) (h : 112 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 44114 frame ∧
      Highway (fun i => orbit v (44114+i)) (Lift.period 7) (twice frame.unit) :=
  Completion.every (B:=112) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) initial M h

#print axioms bounded
#print axioms every
end Bound06
