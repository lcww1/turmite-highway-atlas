import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runBound36 180 0x700800900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f05005105205305405505605705805905a05b05c05d05e05f060061062000001002003004005006007000001002003004005006007008000000000000000001002003004000001002003004000001000000001002003000000000000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006 21 "" 16384 3005
#last_grid gridBound36 runBound36

namespace Bound36
def rule := Lift.literal 179 [6, 14, 22, 30, 38, 46, 47, 48, 49, 53, 54, 56, 61, 66, 67, 68, 69, 70, 79, 87]
def split : Second.Split 6 := ⟨2,4,5,1,0,1,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-6,-19),.south⟩
def schedule := 0x700800900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f05005105205305405505605705805905a05b05c05d05e05f060061062000001002003004005006007000001002003004005006007008000000000000000001002003004000001002003004000001000000001002003000000000000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006

theorem valid : Carrier.Law rule 180 schedule :=
  Lift.checked (k:=179) (rs:=[6, 14, 22, 30, 38, 46, 47, 48, 49, 53, 54, 56, 61, 66, 67, 68, 69, 70, 79, 87]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 6 rule :=
  Lift.compatible (k:=179) (rs:=[6, 14, 22, 30, 38, 46, 47, 48, 49, 53, 54, 56, 61, 66, 67, 68, 69, 70, 79, 87]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 180 schedule 3005 (start 21) gridBound36 := runBound36

theorem grid : Lift.gate 180 13 21 frame split 21807
    (Carrier.stop 180 schedule gridBound36) = true := by decide +kernel

theorem entered : Lift.Entry rule 21807 frame split :=
  Lift.gate_entry valid blank_chain grid

open Balance Reachability

theorem mass : Balance.test ⟨-17,-20,32,39⟩ 90 21 21807
    (Carrier.stop 180 schedule gridBound36) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 21807 ≤ 90 :=
  Balance.measured valid blank_chain mass p

theorem initial : Completion.check (Completion.make rule 90 (by decide) 0 .left) = true :=
  by decide +kernel

theorem every (M : Nat) (h : 90 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 21807 frame ∧
      Highway (fun i => orbit v (21807+i)) (Lift.period 6) (twice frame.unit) :=
  Completion.every (B:=90) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) initial M h

#print axioms bounded
#print axioms every
end Bound36
