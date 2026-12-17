import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runBound51 188 0x800900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f05005105205305405505605705805905a05b05c05d05e05f060061062063064065066067068069000001002003004005006007008009000001002000001002000001002000000001002003000000000000001000001002003004000000001000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007 22 "" 16384 3616
#last_grid gridBound51 runBound51

namespace Bound51
def rule := Lift.literal 187 [7, 16, 25, 34, 43, 52, 54, 55, 60, 62, 63, 64, 65, 69, 70, 73, 76, 79, 89]
def split : Second.Split 7 := ⟨3,5,4,1,0,3,rfl,rfl,rfl⟩
def frame : Frame := ⟨(1,-24),.south⟩
def schedule := 0x800900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f05005105205305405505605705805905a05b05c05d05e05f060061062063064065066067068069000001002003004005006007008009000001002000001002000001002000000001002003000000000000001000001002003004000000001000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007

theorem valid : Carrier.Law rule 188 schedule :=
  Lift.checked (k:=187) (rs:=[7, 16, 25, 34, 43, 52, 54, 55, 60, 62, 63, 64, 65, 69, 70, 73, 76, 79, 89]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 7 rule :=
  Lift.compatible (k:=187) (rs:=[7, 16, 25, 34, 43, 52, 54, 55, 60, 62, 63, 64, 65, 69, 70, 73, 76, 79, 89]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 188 schedule 3616 (start 22) gridBound51 := runBound51

theorem grid : Lift.gate 188 13 22 frame split 29157
    (Carrier.stop 188 schedule gridBound51) = true := by decide +kernel

theorem entered : Lift.Entry rule 29157 frame split :=
  Lift.gate_entry valid blank_chain grid

open Balance Reachability

theorem mass : Balance.test ⟨-18,-25,36,41⟩ 94 22 29157
    (Carrier.stop 188 schedule gridBound51) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 29157 ≤ 94 :=
  Balance.measured valid blank_chain mass p

theorem initial : Completion.check (Completion.make rule 94 (by decide) 0 .left) = true :=
  by decide +kernel

theorem every (M : Nat) (h : 94 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 29157 frame ∧
      Highway (fun i => orbit v (29157+i)) (Lift.period 7) (twice frame.unit) :=
  Completion.every (B:=94) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) initial M h

#print axioms bounded
#print axioms every
end Bound51
