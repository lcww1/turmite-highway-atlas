import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runBound56 170 0x800900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f05005105205305405505605705805905a05b05c05d05e05f060000000000001000001002003004000000000001000000000001002003004000001002003004000000000000000001002003004005006007000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007 11 "" 16384 1271
#last_grid gridBound56 runBound56

namespace Bound56
def rule := Lift.literal 169 [7, 16, 25, 34, 43, 51, 52, 53, 54, 55, 60, 65, 66, 67, 69, 70, 71, 76, 78, 79, 80]
def split : Second.Split 7 := ⟨3,4,7,1,1,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(0,-17),.south⟩
def schedule := 0x800900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f05005105205305405505605705805905a05b05c05d05e05f060000000000001000001002003004000000000001000000000001002003004000001002003004000000000000000001002003004005006007000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007

theorem valid : Carrier.Law rule 170 schedule :=
  Lift.checked (k:=169) (rs:=[7, 16, 25, 34, 43, 51, 52, 53, 54, 55, 60, 65, 66, 67, 69, 70, 71, 76, 78, 79, 80]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 7 rule :=
  Lift.compatible (k:=169) (rs:=[7, 16, 25, 34, 43, 51, 52, 53, 54, 55, 60, 65, 66, 67, 69, 70, 71, 76, 78, 79, 80]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 170 schedule 1271 (start 11) gridBound56 := runBound56

theorem grid : Lift.gate 170 13 11 frame split 10923
    (Carrier.stop 170 schedule gridBound56) = true := by decide +kernel

theorem entered : Lift.Entry rule 10923 frame split :=
  Lift.gate_entry valid blank_chain grid

open Balance Reachability

theorem mass : Balance.test ⟨-7,-18,21,26⟩ 85 11 10923
    (Carrier.stop 170 schedule gridBound56) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 10923 ≤ 85 :=
  Balance.measured valid blank_chain mass p

theorem initial : Completion.check (Completion.make rule 85 (by decide) 0 .left) = true :=
  by decide +kernel

theorem every (M : Nat) (h : 85 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 10923 frame ∧
      Highway (fun i => orbit v (10923+i)) (Lift.period 7) (twice frame.unit) :=
  Completion.every (B:=85) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) initial M h

#print axioms bounded
#print axioms every
end Bound56
