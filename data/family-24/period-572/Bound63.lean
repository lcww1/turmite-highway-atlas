import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runBound63 166 0x700800900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f05005105205305405505605705805905a05b05c05d000001002003004005006007000001002003004000001000001002003000000000001002000001000000001002003004000000001002003004005006000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006 16 "" 16384 3529
#last_grid gridBound63 runBound63

namespace Bound63
def rule := Lift.literal 165 [6, 14, 22, 30, 38, 45, 46, 51, 52, 54, 57, 58, 59, 63, 65, 70, 78]
def split : Second.Split 6 := ⟨2,0,6,1,4,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-11,13),.west⟩
def schedule := 0x700800900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f05005105205305405505605705805905a05b05c05d000001002003004005006007000001002003004000001000001002003000000000001002000001000000001002003004000000001002003004005006000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006

theorem valid : Carrier.Law rule 166 schedule :=
  Lift.checked (k:=165) (rs:=[6, 14, 22, 30, 38, 45, 46, 51, 52, 54, 57, 58, 59, 63, 65, 70, 78]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 6 rule :=
  Lift.compatible (k:=165) (rs:=[6, 14, 22, 30, 38, 45, 46, 51, 52, 54, 57, 58, 59, 63, 65, 70, 78]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 166 schedule 3529 (start 16) gridBound63 := runBound63

theorem grid : Lift.gate 166 15 16 frame split 24170
    (Carrier.stop 166 schedule gridBound63) = true := by decide +kernel

theorem entered : Lift.Entry rule 24170 frame split :=
  Lift.gate_entry valid blank_chain grid

open Balance Reachability

theorem mass : Balance.test ⟨-12,-16,34,33⟩ 83 16 24170
    (Carrier.stop 166 schedule gridBound63) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 24170 ≤ 83 :=
  Balance.measured valid blank_chain mass p

theorem initial : Completion.check (Completion.make rule 83 (by decide) 0 .left) = true :=
  by decide +kernel

theorem every (M : Nat) (h : 83 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 24170 frame ∧
      Highway (fun i => orbit v (24170+i)) (Lift.period 6) (twice frame.unit) :=
  Completion.every (B:=83) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) initial M h

#print axioms bounded
#print axioms every
end Bound63
