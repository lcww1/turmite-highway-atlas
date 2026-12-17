import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runBound57 178 0x700800900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f05005105205305405505605705805905a05b05c05d05e05f060000001002003004005006007000001002003004005006007008000001000001000000001002003004005006007000000001002000000001002003000001000000001002003004005006000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006 26 "" 16384 4000
#last_grid gridBound57 runBound57

namespace Bound57
def rule := Lift.literal 177 [6, 14, 22, 30, 38, 45, 46, 48, 52, 53, 56, 57, 65, 66, 68, 70, 79, 87]
def split : Second.Split 6 := ⟨1,3,1,2,1,5,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-19,-16),.south⟩
def schedule := 0x700800900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f05005105205305405505605705805905a05b05c05d05e05f060000001002003004005006007000001002003004005006007008000001000001000000001002003004005006007000000001002000000001002003000001000000001002003004005006000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006

theorem valid : Carrier.Law rule 178 schedule :=
  Lift.checked (k:=177) (rs:=[6, 14, 22, 30, 38, 45, 46, 48, 52, 53, 56, 57, 65, 66, 68, 70, 79, 87]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 6 rule :=
  Lift.compatible (k:=177) (rs:=[6, 14, 22, 30, 38, 45, 46, 48, 52, 53, 56, 57, 65, 66, 68, 70, 79, 87]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 178 schedule 4000 (start 26) gridBound57 := runBound57

theorem grid : Lift.gate 178 17 26 frame split 29217
    (Carrier.stop 178 schedule gridBound57) = true := by decide +kernel

theorem entered : Lift.Entry rule 29217 frame split :=
  Lift.gate_entry valid blank_chain grid

open Balance Reachability

theorem mass : Balance.test ⟨-22,-21,38,38⟩ 89 26 29217
    (Carrier.stop 178 schedule gridBound57) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 29217 ≤ 89 :=
  Balance.measured valid blank_chain mass p

theorem initial : Completion.check (Completion.make rule 89 (by decide) 0 .left) = true :=
  by decide +kernel

theorem every (M : Nat) (h : 89 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 29217 frame ∧
      Highway (fun i => orbit v (29217+i)) (Lift.period 6) (twice frame.unit) :=
  Completion.every (B:=89) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) initial M h

#print axioms bounded
#print axioms every
end Bound57
