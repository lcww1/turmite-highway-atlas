import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runBound07 164 0x800900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f05005105205305405505605705805905a05b05c05d000000000001000001002000001000001000001002003004005000001000000001002003000000000001002003004005006007000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007 11 "" 16384 1679
#last_grid gridBound07 runBound07

namespace Bound07
def rule := Lift.literal 163 [7, 16, 25, 34, 43, 51, 52, 53, 57, 58, 60, 66, 68, 70, 73, 75, 76, 77]
def split : Second.Split 7 := ⟨0,0,7,4,5,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(0,-17),.south⟩
def schedule := 0x800900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f05005105205305405505605705805905a05b05c05d000000000001000001002000001000001000001002003004005000001000000001002003000000000001002003004005006007000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007

theorem valid : Carrier.Law rule 164 schedule :=
  Lift.checked (k:=163) (rs:=[7, 16, 25, 34, 43, 51, 52, 53, 57, 58, 60, 66, 68, 70, 73, 75, 76, 77]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 7 rule :=
  Lift.compatible (k:=163) (rs:=[7, 16, 25, 34, 43, 51, 52, 53, 57, 58, 60, 66, 68, 70, 73, 75, 76, 77]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 164 schedule 1679 (start 11) gridBound07 := runBound07

theorem grid : Lift.gate 164 13 11 frame split 14935
    (Carrier.stop 164 schedule gridBound07) = true := by decide +kernel

theorem entered : Lift.Entry rule 14935 frame split :=
  Lift.gate_entry valid blank_chain grid

open Balance Reachability

theorem mass : Balance.test ⟨-7,-18,28,28⟩ 82 11 14935
    (Carrier.stop 164 schedule gridBound07) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 14935 ≤ 82 :=
  Balance.measured valid blank_chain mass p

theorem initial : Completion.check (Completion.make rule 82 (by decide) 0 .left) = true :=
  by decide +kernel

theorem every (M : Nat) (h : 82 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 14935 frame ∧
      Highway (fun i => orbit v (14935+i)) (Lift.period 7) (twice frame.unit) :=
  Completion.every (B:=82) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) initial M h

#print axioms bounded
#print axioms every
end Bound07
