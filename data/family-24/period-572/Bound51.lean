import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runBound51 164 0x700800900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f05005105205305405505605705805905a05b000001002003004005006000001002003000001000000001000001000000000001002000000000001002003004005000000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006 13 "" 16384 2489
#last_grid gridBound51 runBound51

namespace Bound51
def rule := Lift.literal 163 [6, 14, 22, 30, 38, 46, 47, 53, 54, 55, 58, 59, 60, 62, 64, 65, 67, 71, 78]
def split : Second.Split 6 := ⟨2,2,4,1,2,2,rfl,rfl,rfl⟩
def frame : Frame := ⟨(22,-12),.east⟩
def schedule := 0x700800900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f05005105205305405505605705805905a05b000001002003004005006000001002003000001000000001000001000000000001002000000000001002003004005000000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006

theorem valid : Carrier.Law rule 164 schedule :=
  Lift.checked (k:=163) (rs:=[6, 14, 22, 30, 38, 46, 47, 53, 54, 55, 58, 59, 60, 62, 64, 65, 67, 71, 78]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 6 rule :=
  Lift.compatible (k:=163) (rs:=[6, 14, 22, 30, 38, 46, 47, 53, 54, 55, 58, 59, 60, 62, 64, 65, 67, 71, 78]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 164 schedule 2489 (start 13) gridBound51 := runBound51

theorem grid : Lift.gate 164 20 13 frame split 19020
    (Carrier.stop 164 schedule gridBound51) = true := by decide +kernel

theorem entered : Lift.Entry rule 19020 frame split :=
  Lift.gate_entry valid blank_chain grid

open Balance Reachability

theorem mass : Balance.test ⟨-9,-20,33,34⟩ 82 13 19020
    (Carrier.stop 164 schedule gridBound51) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 19020 ≤ 82 :=
  Balance.measured valid blank_chain mass p

theorem initial : Completion.check (Completion.make rule 82 (by decide) 0 .left) = true :=
  by decide +kernel

theorem every (M : Nat) (h : 82 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 19020 frame ∧
      Highway (fun i => orbit v (19020+i)) (Lift.period 6) (twice frame.unit) :=
  Completion.every (B:=82) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) initial M h

#print axioms bounded
#print axioms every
end Bound51
