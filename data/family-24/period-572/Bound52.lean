import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runBound52 150 0x700800900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f050051052053054055056057000001000000001002000000000001002003000000000001000001002000000001000000001002003004005006000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006 21 "" 16384 2024
#last_grid gridBound52 runBound52

namespace Bound52
def rule := Lift.literal 149 [6, 14, 22, 30, 38, 45, 46, 48, 49, 52, 54, 55, 56, 60, 61, 62, 65, 66, 68]
def split : Second.Split 6 := ⟨2,2,3,1,2,3,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-16,-4),.west⟩
def schedule := 0x700800900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f050051052053054055056057000001000000001002000000000001002003000000000001000001002000000001000000001002003004005006000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006

theorem valid : Carrier.Law rule 150 schedule :=
  Lift.checked (k:=149) (rs:=[6, 14, 22, 30, 38, 45, 46, 48, 49, 52, 54, 55, 56, 60, 61, 62, 65, 66, 68]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 6 rule :=
  Lift.compatible (k:=149) (rs:=[6, 14, 22, 30, 38, 45, 46, 48, 49, 52, 54, 55, 56, 60, 61, 62, 65, 66, 68]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 150 schedule 2024 (start 21) gridBound52 := runBound52

theorem grid : Lift.gate 150 27 21 frame split 14404
    (Carrier.stop 150 schedule gridBound52) = true := by decide +kernel

theorem entered : Lift.Entry rule 14404 frame split :=
  Lift.gate_entry valid blank_chain grid

open Balance Reachability

theorem mass : Balance.test ⟨-17,-20,26,32⟩ 75 21 14404
    (Carrier.stop 150 schedule gridBound52) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 14404 ≤ 75 :=
  Balance.measured valid blank_chain mass p

theorem initial : Completion.check (Completion.make rule 75 (by decide) 0 .left) = true :=
  by decide +kernel

theorem every (M : Nat) (h : 75 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 14404 frame ∧
      Highway (fun i => orbit v (14404+i)) (Lift.period 6) (twice frame.unit) :=
  Completion.every (B:=75) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) initial M h

#print axioms bounded
#print axioms every
end Bound52
