import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runBound93 172 0x800900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f05005105205305405505605705805905a05b05c05d05e05f060061000000000000000001002003004005006007000000001000000001002003004005006007000000000000000000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007 19 "" 16384 1687
#last_grid gridBound93 runBound93

namespace Bound93
def rule := Lift.literal 171 [7, 16, 25, 34, 43, 52, 53, 54, 55, 56, 57, 65, 66, 68, 69, 77, 78, 79, 80, 81]
def split : Second.Split 7 := ⟨3,0,2,1,5,5,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-6,-11),.south⟩
def schedule := 0x800900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f05005105205305405505605705805905a05b05c05d05e05f060061000000000000000001002003004005006007000000001000000001002003004005006007000000000000000000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007

theorem valid : Carrier.Law rule 172 schedule :=
  Lift.checked (k:=171) (rs:=[7, 16, 25, 34, 43, 52, 53, 54, 55, 56, 57, 65, 66, 68, 69, 77, 78, 79, 80, 81]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 7 rule :=
  Lift.compatible (k:=171) (rs:=[7, 16, 25, 34, 43, 52, 53, 54, 55, 56, 57, 65, 66, 68, 69, 77, 78, 79, 80, 81]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 172 schedule 1687 (start 19) gridBound93 := runBound93

theorem grid : Lift.gate 172 13 19 frame split 14979
    (Carrier.stop 172 schedule gridBound93) = true := by decide +kernel

theorem entered : Lift.Entry rule 14979 frame split :=
  Lift.gate_entry valid blank_chain grid

open Balance Reachability

theorem mass : Balance.test ⟨-15,-12,28,29⟩ 86 19 14979
    (Carrier.stop 172 schedule gridBound93) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 14979 ≤ 86 :=
  Balance.measured valid blank_chain mass p

theorem initial : Completion.check (Completion.make rule 86 (by decide) 0 .left) = true :=
  by decide +kernel

theorem every (M : Nat) (h : 86 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 14979 frame ∧
      Highway (fun i => orbit v (14979+i)) (Lift.period 7) (twice frame.unit) :=
  Completion.every (B:=86) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) initial M h

#print axioms bounded
#print axioms every
end Bound93
