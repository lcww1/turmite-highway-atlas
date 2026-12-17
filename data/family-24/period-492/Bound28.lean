import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runBound28 164 0x600700800900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f05005105205305405505605705805905a05b05c000001002003004005006000001002003004005000000001002003000001002003000001000001000001000000000001002003004000000000001002003004005000001002003004005006000001002003004005006000001002003004005006000001002003004005006000001002003004005 26 "" 16384 5461
#last_grid gridBound28 runBound28

namespace Bound28
def rule := Lift.literal 163 [5, 12, 19, 26, 33, 39, 40, 41, 46, 47, 48, 50, 52, 54, 58, 62, 63, 69, 76]
def split : Second.Split 5 := ⟨1,3,1,1,0,4,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-17,15),.west⟩
def schedule := 0x600700800900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f05005105205305405505605705805905a05b05c000001002003004005006000001002003004005000000001002003000001002003000001000001000001000000000001002003004000000000001002003004005000001002003004005006000001002003004005006000001002003004005006000001002003004005006000001002003004005

theorem valid : Carrier.Law rule 164 schedule :=
  Lift.checked (k:=163) (rs:=[5, 12, 19, 26, 33, 39, 40, 41, 46, 47, 48, 50, 52, 54, 58, 62, 63, 69, 76]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 5 rule :=
  Lift.compatible (k:=163) (rs:=[5, 12, 19, 26, 33, 39, 40, 41, 46, 47, 48, 50, 52, 54, 58, 62, 63, 69, 76]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 164 schedule 5461 (start 26) gridBound28 := runBound28

theorem grid : Lift.gate 164 19 26 frame split 32094
    (Carrier.stop 164 schedule gridBound28) = true := by decide +kernel

theorem entered : Lift.Entry rule 32094 frame split :=
  Lift.gate_entry valid blank_chain grid

open Balance Reachability

theorem mass : Balance.test ⟨-22,-19,40,42⟩ 82 26 32094
    (Carrier.stop 164 schedule gridBound28) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 32094 ≤ 82 :=
  Balance.measured valid blank_chain mass p

theorem initial : Completion.check (Completion.make rule 82 (by decide) 0 .left) = true :=
  by decide +kernel

theorem every (M : Nat) (h : 82 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 32094 frame ∧
      Highway (fun i => orbit v (32094+i)) (Lift.period 5) (twice frame.unit) :=
  Completion.every (B:=82) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) initial M h

#print axioms bounded
#print axioms every
end Bound28
