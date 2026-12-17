import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runBound16 204 0x800900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f05005105205305405505605705805905a05b05c05d05e05f06006106206306406506606706806906a06b06c06d06e06f07000000100200300400500600700800000100200300400500600700800000100000000100000000100200300400000100000100000100200300400500600000000000100200300400500600700800900a00b00c000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007 31 "" 16384 4036
#last_grid gridBound16 runBound16

namespace Bound16
def rule := Lift.literal 203 [7, 16, 25, 34, 43, 56, 57, 58, 65, 67, 69, 74, 75, 77, 78, 80, 89, 98]
def split : Second.Split 7 := ⟨4,3,7,0,2,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-26,18),.west⟩
def schedule := 0x800900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f05005105205305405505605705805905a05b05c05d05e05f06006106206306406506606706806906a06b06c06d06e06f07000000100200300400500600700800000100200300400500600700800000100000000100000000100200300400000100000100000100200300400500600000000000100200300400500600700800900a00b00c000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007

theorem valid : Carrier.Law rule 204 schedule :=
  Lift.checked (k:=203) (rs:=[7, 16, 25, 34, 43, 56, 57, 58, 65, 67, 69, 74, 75, 77, 78, 80, 89, 98]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 7 rule :=
  Lift.compatible (k:=203) (rs:=[7, 16, 25, 34, 43, 56, 57, 58, 65, 67, 69, 74, 75, 77, 78, 80, 89, 98]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 204 schedule 4036 (start 31) gridBound16 := runBound16

theorem grid : Lift.gate 204 15 31 frame split 36148
    (Carrier.stop 204 schedule gridBound16) = true := by decide +kernel

theorem entered : Lift.Entry rule 36148 frame split :=
  Lift.gate_entry valid blank_chain grid

open Balance Reachability

theorem mass : Balance.test ⟨-27,-14,41,36⟩ 102 31 36148
    (Carrier.stop 204 schedule gridBound16) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 36148 ≤ 102 :=
  Balance.measured valid blank_chain mass p

theorem initial : Completion.check (Completion.make rule 102 (by decide) 0 .left) = true :=
  by decide +kernel

theorem every (M : Nat) (h : 102 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 36148 frame ∧
      Highway (fun i => orbit v (36148+i)) (Lift.period 7) (twice frame.unit) :=
  Completion.every (B:=102) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) initial M h

#print axioms bounded
#print axioms every
end Bound16
