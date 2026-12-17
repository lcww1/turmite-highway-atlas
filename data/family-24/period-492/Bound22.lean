import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runBound22 160 0x600700800900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f050051052053054055056057058000001002003004005006000001002003004005006007008000001000000001000001002000000000000001000000000000000001000001002003004005006007000001002003004005006000001002003004005006000001002003004005006000001002003004005006000001002003004005 27 "" 16384 4361
#last_grid gridBound22 runBound22

namespace Bound22
def rule := Lift.literal 159 [5, 12, 19, 26, 33, 41, 43, 44, 45, 46, 47, 49, 50, 51, 52, 55, 57, 58, 60, 69, 76]
def split : Second.Split 5 := ⟨0,3,4,2,0,1,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-5,24),.north⟩
def schedule := 0x600700800900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f050051052053054055056057058000001002003004005006000001002003004005006007008000001000000001000001002000000000000001000000000000000001000001002003004005006007000001002003004005006000001002003004005006000001002003004005006000001002003004005006000001002003004005

theorem valid : Carrier.Law rule 160 schedule :=
  Lift.checked (k:=159) (rs:=[5, 12, 19, 26, 33, 41, 43, 44, 45, 46, 47, 49, 50, 51, 52, 55, 57, 58, 60, 69, 76]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 5 rule :=
  Lift.compatible (k:=159) (rs:=[5, 12, 19, 26, 33, 41, 43, 44, 45, 46, 47, 49, 50, 51, 52, 55, 57, 58, 60, 69, 76]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 160 schedule 4361 (start 27) gridBound22 := runBound22

theorem grid : Lift.gate 160 13 27 frame split 24321
    (Carrier.stop 160 schedule gridBound22) = true := by decide +kernel

theorem entered : Lift.Entry rule 24321 frame split :=
  Lift.gate_entry valid blank_chain grid

open Balance Reachability

theorem mass : Balance.test ⟨-23,-15,39,41⟩ 80 27 24321
    (Carrier.stop 160 schedule gridBound22) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 24321 ≤ 80 :=
  Balance.measured valid blank_chain mass p

theorem initial : Completion.check (Completion.make rule 80 (by decide) 0 .left) = true :=
  by decide +kernel

theorem every (M : Nat) (h : 80 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 24321 frame ∧
      Highway (fun i => orbit v (24321+i)) (Lift.period 5) (twice frame.unit) :=
  Completion.every (B:=80) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) initial M h

#print axioms bounded
#print axioms every
end Bound22
