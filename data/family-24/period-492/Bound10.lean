import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runBound10 180 0x600700800900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f05005105205305405505605705805905a05b05c05d05e05f06006106206306406500000100200300400500600000100200300400500600000100200300400500600000000100000100200300400500600700800900a00b00c000000000001002003004000001002003004005000001002003004005006000001002003004005006000001002003004005006000001002003004005006000001002003004005 20 "" 16384 4365
#last_grid gridBound10 runBound10

namespace Bound10
def rule := Lift.literal 179 [5, 12, 19, 26, 33, 39, 44, 45, 46, 59, 61, 62, 69, 76, 83]
def split : Second.Split 5 := ⟨2,2,1,0,1,4,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-9,25),.west⟩
def schedule := 0x600700800900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f05005105205305405505605705805905a05b05c05d05e05f06006106206306406500000100200300400500600000100200300400500600000100200300400500600000000100000100200300400500600700800900a00b00c000000000001002003004000001002003004005000001002003004005006000001002003004005006000001002003004005006000001002003004005006000001002003004005

theorem valid : Carrier.Law rule 180 schedule :=
  Lift.checked (k:=179) (rs:=[5, 12, 19, 26, 33, 39, 44, 45, 46, 59, 61, 62, 69, 76, 83]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 5 rule :=
  Lift.compatible (k:=179) (rs:=[5, 12, 19, 26, 33, 39, 44, 45, 46, 59, 61, 62, 69, 76, 83]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 180 schedule 4365 (start 20) gridBound10 := runBound10

theorem grid : Lift.gate 180 15 20 frame split 29550
    (Carrier.stop 180 schedule gridBound10) = true := by decide +kernel

theorem entered : Lift.Entry rule 29550 frame split :=
  Lift.gate_entry valid blank_chain grid

open Balance Reachability

theorem mass : Balance.test ⟨-16,-14,39,43⟩ 90 20 29550
    (Carrier.stop 180 schedule gridBound10) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 29550 ≤ 90 :=
  Balance.measured valid blank_chain mass p

theorem initial : Completion.check (Completion.make rule 90 (by decide) 0 .left) = true :=
  by decide +kernel

theorem every (M : Nat) (h : 90 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 29550 frame ∧
      Highway (fun i => orbit v (29550+i)) (Lift.period 5) (twice frame.unit) :=
  Completion.every (B:=90) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) initial M h

#print axioms bounded
#print axioms every
end Bound10
