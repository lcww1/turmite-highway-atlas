import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runBound13 174 0x700800900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f05005105205305405505605705805905a05b05c05d000001002003004005006007000001002003004005006000000000001002003000001002003004005006000000001000000001000001002003000001000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006 27 "" 16384 4294
#last_grid gridBound13 runBound13

namespace Bound13
def rule := Lift.literal 173 [6, 14, 22, 30, 38, 46, 48, 52, 54, 55, 57, 58, 65, 69, 70, 71, 78, 86]
def split : Second.Split 6 := ⟨0,1,6,3,3,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-22,28),.west⟩
def schedule := 0x700800900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f05005105205305405505605705805905a05b05c05d000001002003004005006007000001002003004005006000000000001002003000001002003004005006000000001000000001000001002003000001000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006

theorem valid : Carrier.Law rule 174 schedule :=
  Lift.checked (k:=173) (rs:=[6, 14, 22, 30, 38, 46, 48, 52, 54, 55, 57, 58, 65, 69, 70, 71, 78, 86]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 6 rule :=
  Lift.compatible (k:=173) (rs:=[6, 14, 22, 30, 38, 46, 48, 52, 54, 55, 57, 58, 65, 69, 70, 71, 78, 86]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 174 schedule 4294 (start 27) gridBound13 := runBound13

theorem grid : Lift.gate 174 14 27 frame split 30520
    (Carrier.stop 174 schedule gridBound13) = true := by decide +kernel

theorem entered : Lift.Entry rule 30520 frame split :=
  Lift.gate_entry valid blank_chain grid

open Balance Reachability

theorem mass : Balance.test ⟨-23,-10,43,41⟩ 87 27 30520
    (Carrier.stop 174 schedule gridBound13) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 30520 ≤ 87 :=
  Balance.measured valid blank_chain mass p

theorem initial : Completion.check (Completion.make rule 87 (by decide) 0 .left) = true :=
  by decide +kernel

theorem every (M : Nat) (h : 87 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 30520 frame ∧
      Highway (fun i => orbit v (30520+i)) (Lift.period 6) (twice frame.unit) :=
  Completion.every (B:=87) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) initial M h

#print axioms bounded
#print axioms every
end Bound13
