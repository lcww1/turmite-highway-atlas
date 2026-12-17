import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runBound71 210 0x800900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f05005105205305405505605705805905a05b05c05d05e05f06006106206306406506606706806906a06b06c06d06e06f07007107207307407507600000100200300400500600700800000100200300400500600700800900a00b00c00000100000000000000000000100000100000100000100200300400500600700800900a00b00c00d00e00f010011012013000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007 24 "" 16384 4185
#last_grid gridBound71 runBound71

namespace Bound71
def rule := Lift.literal 209 [7, 16, 25, 34, 43, 63, 65, 67, 69, 70, 71, 72, 73, 74, 76, 89, 98]
def split : Second.Split 7 := ⟨3,3,0,1,2,7,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-19,29),.west⟩
def schedule := 0x800900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f05005105205305405505605705805905a05b05c05d05e05f06006106206306406506606706806906a06b06c06d06e06f07007107207307407507600000100200300400500600700800000100200300400500600700800900a00b00c00000100000000000000000000100000100000100000100200300400500600700800900a00b00c00d00e00f010011012013000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007

theorem valid : Carrier.Law rule 210 schedule :=
  Lift.checked (k:=209) (rs:=[7, 16, 25, 34, 43, 63, 65, 67, 69, 70, 71, 72, 73, 74, 76, 89, 98]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 7 rule :=
  Lift.compatible (k:=209) (rs:=[7, 16, 25, 34, 43, 63, 65, 67, 69, 70, 71, 72, 73, 74, 76, 89, 98]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 210 schedule 4185 (start 24) gridBound71 := runBound71

theorem grid : Lift.gate 210 17 24 frame split 40150
    (Carrier.stop 210 schedule gridBound71) = true := by decide +kernel

theorem entered : Lift.Entry rule 40150 frame split :=
  Lift.gate_entry valid blank_chain grid

open Balance Reachability

theorem mass : Balance.test ⟨-20,-11,36,46⟩ 105 24 40150
    (Carrier.stop 210 schedule gridBound71) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 40150 ≤ 105 :=
  Balance.measured valid blank_chain mass p

theorem initial : Completion.check (Completion.make rule 105 (by decide) 0 .left) = true :=
  by decide +kernel

theorem every (M : Nat) (h : 105 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 40150 frame ∧
      Highway (fun i => orbit v (40150+i)) (Lift.period 7) (twice frame.unit) :=
  Completion.every (B:=105) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) initial M h

#print axioms bounded
#print axioms every
end Bound71
