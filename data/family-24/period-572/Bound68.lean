import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runBound68 184 0x700800900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f05005105205305405505605705805905a05b05c05d05e05f060061062063064065066067000001002003004005006007000001002003004005006000000001002000001000001002003004000001002003004005006000000000000000001002000000001002003004005006000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006 21 "" 16384 3023
#last_grid gridBound68 runBound68

namespace Bound68
def rule := Lift.literal 183 [6, 14, 22, 30, 38, 45, 46, 49, 50, 51, 52, 53, 60, 65, 67, 70, 71, 78, 86]
def split : Second.Split 6 := ⟨2,0,1,1,4,5,rfl,rfl,rfl⟩
def frame : Frame := ⟨(8,-18),.east⟩
def schedule := 0x700800900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f05005105205305405505605705805905a05b05c05d05e05f060061062063064065066067000001002003004005006007000001002003004005006000000001002000001000001002003004000001002003004005006000000000000000001002000000001002003004005006000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006

theorem valid : Carrier.Law rule 184 schedule :=
  Lift.checked (k:=183) (rs:=[6, 14, 22, 30, 38, 45, 46, 49, 50, 51, 52, 53, 60, 65, 67, 70, 71, 78, 86]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 6 rule :=
  Lift.compatible (k:=183) (rs:=[6, 14, 22, 30, 38, 45, 46, 49, 50, 51, 52, 53, 60, 65, 67, 70, 71, 78, 86]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 184 schedule 3023 (start 21) gridBound68 := runBound68

theorem grid : Lift.gate 184 15 21 frame split 20548
    (Carrier.stop 184 schedule gridBound68) = true := by decide +kernel

theorem entered : Lift.Entry rule 20548 frame split :=
  Lift.gate_entry valid blank_chain grid

open Balance Reachability

theorem mass : Balance.test ⟨-17,-21,34,35⟩ 92 21 20548
    (Carrier.stop 184 schedule gridBound68) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 20548 ≤ 92 :=
  Balance.measured valid blank_chain mass p

theorem initial : Completion.check (Completion.make rule 92 (by decide) 0 .left) = true :=
  by decide +kernel

theorem every (M : Nat) (h : 92 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 20548 frame ∧
      Highway (fun i => orbit v (20548+i)) (Lift.period 6) (twice frame.unit) :=
  Completion.every (B:=92) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) initial M h

#print axioms bounded
#print axioms every
end Bound68
