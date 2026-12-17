import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runBound00 168 0x700800900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f05005105205305405505605705805905a05b05c05d05e000001002003004005006007000001000000000000001000001002000001002000000001002000001000000000000001000001000001002003004005006000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006 33 "" 16384 6806
#last_grid gridBound00 runBound00

namespace Bound00
def rule := Lift.literal 167 [6, 14, 22, 30, 38, 45, 47, 49, 50, 51, 52, 54, 57, 58, 61, 64, 66, 67, 68, 69, 71, 79]
def split : Second.Split 6 := ⟨0,0,0,3,4,6,rfl,rfl,rfl⟩
def frame : Frame := ⟨(15,-17),.east⟩
def schedule := 0x700800900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f05005105205305405505605705805905a05b05c05d05e000001002003004005006007000001000000000000001000001002000001002000000001002000001000000000000001000001000001002003004005006000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006

theorem valid : Carrier.Law rule 168 schedule :=
  Lift.checked (k:=167) (rs:=[6, 14, 22, 30, 38, 45, 47, 49, 50, 51, 52, 54, 57, 58, 61, 64, 66, 67, 68, 69, 71, 79]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 6 rule :=
  Lift.compatible (k:=167) (rs:=[6, 14, 22, 30, 38, 45, 47, 49, 50, 51, 52, 54, 57, 58, 61, 64, 66, 67, 68, 69, 71, 79]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 168 schedule 6806 (start 33) gridBound00 := runBound00

theorem grid : Lift.gate 168 15 33 frame split 42930
    (Carrier.stop 168 schedule gridBound00) = true := by decide +kernel

theorem entered : Lift.Entry rule 42930 frame split :=
  Lift.gate_entry valid blank_chain grid

open Balance Reachability

theorem mass : Balance.test ⟨-29,-20,46,41⟩ 84 33 42930
    (Carrier.stop 168 schedule gridBound00) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 42930 ≤ 84 :=
  Balance.measured valid blank_chain mass p

theorem initial : Completion.check (Completion.make rule 84 (by decide) 0 .left) = true :=
  by decide +kernel

theorem every (M : Nat) (h : 84 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 42930 frame ∧
      Highway (fun i => orbit v (42930+i)) (Lift.period 6) (twice frame.unit) :=
  Completion.every (B:=84) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) initial M h

#print axioms bounded
#print axioms every
end Bound00
