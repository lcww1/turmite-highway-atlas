import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runBound53 188 0x800900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f05005105205305405505605705805905a05b05c05d05e05f060061062063064065066067068069000001002003004005006007008009000001000000001002003004005006000000000000001000000000000000001000000001002000000001002003004005006007008009000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007 19 "" 16384 3428
#last_grid gridBound53 runBound53

namespace Bound53
def rule := Lift.literal 187 [7, 16, 25, 34, 43, 53, 54, 57, 58, 60, 61, 62, 63, 64, 66, 67, 68, 69, 76, 77, 79, 89]
def split : Second.Split 7 := ⟨3,5,2,1,0,5,rfl,rfl,rfl⟩
def frame : Frame := ⟨(11,-23),.east⟩
def schedule := 0x800900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f05005105205305405505605705805905a05b05c05d05e05f060061062063064065066067068069000001002003004005006007008009000001000000001002003004005006000000000000001000000000000000001000000001002000000001002003004005006007008009000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007

theorem valid : Carrier.Law rule 188 schedule :=
  Lift.checked (k:=187) (rs:=[7, 16, 25, 34, 43, 53, 54, 57, 58, 60, 61, 62, 63, 64, 66, 67, 68, 69, 76, 77, 79, 89]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 7 rule :=
  Lift.compatible (k:=187) (rs:=[7, 16, 25, 34, 43, 53, 54, 57, 58, 60, 61, 62, 63, 64, 66, 67, 68, 69, 76, 77, 79, 89]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 188 schedule 3428 (start 19) gridBound53 := runBound53

theorem grid : Lift.gate 188 15 19 frame split 28230
    (Carrier.stop 188 schedule gridBound53) = true := by decide +kernel

theorem entered : Lift.Entry rule 28230 frame split :=
  Lift.gate_entry valid blank_chain grid

open Balance Reachability

theorem mass : Balance.test ⟨-15,-26,31,47⟩ 94 19 28230
    (Carrier.stop 188 schedule gridBound53) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 28230 ≤ 94 :=
  Balance.measured valid blank_chain mass p

theorem initial : Completion.check (Completion.make rule 94 (by decide) 0 .left) = true :=
  by decide +kernel

theorem every (M : Nat) (h : 94 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 28230 frame ∧
      Highway (fun i => orbit v (28230+i)) (Lift.period 7) (twice frame.unit) :=
  Completion.every (B:=94) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) initial M h

#print axioms bounded
#print axioms every
end Bound53
