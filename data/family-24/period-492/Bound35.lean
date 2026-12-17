import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runBound35 186 0x600700800900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f05005105205305405505605705805905a05b05c05d05e05f06006106206306400000100200300400500600000100200300400500600000100200300400500600000100200300400500600700800900a000001002000000001000000001002000001002000000000001002003000001002003004005000001002003004005006000001002003004005006000001002003004005006000001002003004005006000001002003004005 21 "" 16384 6012
#last_grid gridBound35 runBound35

namespace Bound35
def rule := Lift.literal 185 [5, 12, 19, 26, 33, 39, 43, 44, 45, 48, 51, 52, 54, 55, 58, 69, 76, 83, 90]
def split : Second.Split 5 := ⟨1,2,0,1,1,5,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-16,14),.west⟩
def schedule := 0x600700800900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f05005105205305405505605705805905a05b05c05d05e05f06006106206306400000100200300400500600000100200300400500600000100200300400500600000100200300400500600700800900a000001002000000001000000001002000001002000000000001002003000001002003004005000001002003004005006000001002003004005006000001002003004005006000001002003004005006000001002003004005

theorem valid : Carrier.Law rule 186 schedule :=
  Lift.checked (k:=185) (rs:=[5, 12, 19, 26, 33, 39, 43, 44, 45, 48, 51, 52, 54, 55, 58, 69, 76, 83, 90]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 5 rule :=
  Lift.compatible (k:=185) (rs:=[5, 12, 19, 26, 33, 39, 43, 44, 45, 48, 51, 52, 54, 55, 58, 69, 76, 83, 90]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 186 schedule 6012 (start 21) gridBound35 := runBound35

theorem grid : Lift.gate 186 16 21 frame split 34308
    (Carrier.stop 186 schedule gridBound35) = true := by decide +kernel

theorem entered : Lift.Entry rule 34308 frame split :=
  Lift.gate_entry valid blank_chain grid

open Balance Reachability

theorem mass : Balance.test ⟨-17,-22,37,41⟩ 93 21 34308
    (Carrier.stop 186 schedule gridBound35) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 34308 ≤ 93 :=
  Balance.measured valid blank_chain mass p

theorem initial : Completion.check (Completion.make rule 93 (by decide) 0 .left) = true :=
  by decide +kernel

theorem every (M : Nat) (h : 93 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 34308 frame ∧
      Highway (fun i => orbit v (34308+i)) (Lift.period 5) (twice frame.unit) :=
  Completion.every (B:=93) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) initial M h

#print axioms bounded
#print axioms every
end Bound35
