import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runBound15 198 0x600700800900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f05005105205305405505605705805905a05b05c05d05e05f060061062063064065066067068069000001002003004005006000001002003004005006000001002003004005006000001002003004005006000001002003004005006000001000001002003004000000000001000000001002003000000000000000001000001002003004005006000001002003004005006000001002003004005006000001002003004005006000001002003004005006000001002003004005 27 "" 16384 9799
#last_grid gridBound15 runBound15

namespace Bound15
def rule := Lift.literal 197 [5, 12, 19, 26, 33, 40, 42, 43, 44, 45, 46, 50, 51, 53, 54, 55, 60, 62, 69, 76, 83, 90, 97]
def split : Second.Split 5 := ⟨0,2,3,2,1,2,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-3,36),.north⟩
def schedule := 0x600700800900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f05005105205305405505605705805905a05b05c05d05e05f060061062063064065066067068069000001002003004005006000001002003004005006000001002003004005006000001002003004005006000001002003004005006000001000001002003004000000000001000000001002003000000000000000001000001002003004005006000001002003004005006000001002003004005006000001002003004005006000001002003004005006000001002003004005

theorem valid : Carrier.Law rule 198 schedule :=
  Lift.checked (k:=197) (rs:=[5, 12, 19, 26, 33, 40, 42, 43, 44, 45, 46, 50, 51, 53, 54, 55, 60, 62, 69, 76, 83, 90, 97]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 5 rule :=
  Lift.compatible (k:=197) (rs:=[5, 12, 19, 26, 33, 40, 42, 43, 44, 45, 46, 50, 51, 53, 54, 55, 60, 62, 69, 76, 83, 90, 97]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 198 schedule 9799 (start 27) gridBound15 := runBound15

theorem grid : Lift.gate 198 13 27 frame split 53285
    (Carrier.stop 198 schedule gridBound15) = true := by decide +kernel

theorem entered : Lift.Entry rule 53285 frame split :=
  Lift.gate_entry valid blank_chain grid

open Balance Reachability

theorem mass : Balance.test ⟨-23,-16,54,54⟩ 99 27 53285
    (Carrier.stop 198 schedule gridBound15) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 53285 ≤ 99 :=
  Balance.measured valid blank_chain mass p

theorem initial : Completion.check (Completion.make rule 99 (by decide) 0 .left) = true :=
  by decide +kernel

theorem every (M : Nat) (h : 99 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 53285 frame ∧
      Highway (fun i => orbit v (53285+i)) (Lift.period 5) (twice frame.unit) :=
  Completion.every (B:=99) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) initial M h

#print axioms bounded
#print axioms every
end Bound15
