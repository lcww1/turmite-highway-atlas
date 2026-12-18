import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runBound71 182 0x900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f05005105205305405505605705805905a05b05c05d05e05f060061062063064065066000001002003000000001000001000000001002003004005000000001002000001000001000000001000000000000001002003004005006007008000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008 19 "" 16384 2553
#last_grid gridBound71 runBound71

namespace Bound71
def rule := Lift.literal 181 [8, 18, 28, 38, 48, 57, 58, 59, 60, 62, 63, 65, 67, 70, 71, 77, 78, 80, 82, 83, 87]
def split : Second.Split 8 := ⟨4,6,0,1,0,8,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-3,15),.west⟩
def schedule := 0x900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f05005105205305405505605705805905a05b05c05d05e05f060061062063064065066000001002003000000001000001000000001002003004005000000001002000001000001000000001000000000000001002003004005006007008000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008

theorem valid : Carrier.Law rule 182 schedule :=
  Lift.checked (k:=181) (rs:=[8, 18, 28, 38, 48, 57, 58, 59, 60, 62, 63, 65, 67, 70, 71, 77, 78, 80, 82, 83, 87]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 8 rule :=
  Lift.compatible (k:=181) (rs:=[8, 18, 28, 38, 48, 57, 58, 59, 60, 62, 63, 65, 67, 70, 71, 77, 78, 80, 82, 83, 87]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 182 schedule 2553 (start 19) gridBound71 := runBound71

theorem grid : Lift.gate 182 15 19 frame split 21602
    (Carrier.stop 182 schedule gridBound71) = true := by decide +kernel

theorem entered : Lift.Entry rule 21602 frame split :=
  Lift.gate_entry valid blank_chain grid

open Balance Reachability

theorem mass : Balance.test ⟨-15,-13,35,32⟩ 91 19 21602
    (Carrier.stop 182 schedule gridBound71) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 21602 ≤ 91 :=
  Balance.measured valid blank_chain mass p

theorem initial : Completion.check (Completion.make rule 91 (by decide) 0 .left) = true :=
  by decide +kernel

theorem every (M : Nat) (h : 91 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 21602 frame ∧
      Highway (fun i => orbit v (21602+i)) (Lift.period 8) (twice frame.unit) :=
  Completion.every (B:=91) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) initial M h

#print axioms bounded
#print axioms every
end Bound71
