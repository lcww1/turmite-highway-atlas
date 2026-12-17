import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runBound09 186 0x700800900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f05005105205305405505605705805905a05b05c05d05e05f06006106206306406506606706806900000100200300400500600700000100200300400500600000000100200000100000100200000000100200300000000000100200000000000000100200300400500600700800900a000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006 33 "" 16384 10128
#last_grid gridBound09 runBound09

namespace Bound09
def rule := Lift.literal 185 [6, 14, 22, 30, 38, 49, 50, 51, 52, 55, 56, 57, 61, 62, 65, 67, 70, 71, 78, 86]
def split : Second.Split 6 := ⟨0,1,2,3,3,4,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-28,-26),.west⟩
def schedule := 0x700800900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f05005105205305405505605705805905a05b05c05d05e05f06006106206306406506606706806900000100200300400500600700000100200300400500600000000100200000100000100200000000100200300000000000100200000000000000100200300400500600700800900a000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006

theorem valid : Carrier.Law rule 186 schedule :=
  Lift.checked (k:=185) (rs:=[6, 14, 22, 30, 38, 49, 50, 51, 52, 55, 56, 57, 61, 62, 65, 67, 70, 71, 78, 86]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 6 rule :=
  Lift.compatible (k:=185) (rs:=[6, 14, 22, 30, 38, 49, 50, 51, 52, 55, 56, 57, 61, 62, 65, 67, 70, 71, 78, 86]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 186 schedule 10128 (start 33) gridBound09 := runBound09

theorem grid : Lift.gate 186 58 33 frame split 69400
    (Carrier.stop 186 schedule gridBound09) = true := by decide +kernel

theorem entered : Lift.Entry rule 69400 frame split :=
  Lift.gate_entry valid blank_chain grid

open Balance Reachability

theorem mass : Balance.test ⟨-29,-45,61,66⟩ 93 33 69400
    (Carrier.stop 186 schedule gridBound09) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 69400 ≤ 93 :=
  Balance.measured valid blank_chain mass p

theorem initial : Completion.check (Completion.make rule 93 (by decide) 0 .left) = true :=
  by decide +kernel

theorem every (M : Nat) (h : 93 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 69400 frame ∧
      Highway (fun i => orbit v (69400+i)) (Lift.period 6) (twice frame.unit) :=
  Completion.every (B:=93) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) initial M h

#print axioms bounded
#print axioms every
end Bound09
