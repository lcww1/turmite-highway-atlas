import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runBound12 150 0x600700800900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f050051052053054055000001002003004005006000001000001000000000000000001002003000000000001000000000001002003004000001002003004005000001002003004005006000001002003004005006000001002003004005006000001002003004005006000001002003004005 38 "" 16384 4315
#last_grid gridBound12 runBound12

namespace Bound12
def rule := Lift.literal 149 [5, 12, 19, 26, 33, 39, 44, 45, 46, 48, 49, 50, 54, 55, 56, 57, 58, 60, 62, 69]
def split : Second.Split 5 := ⟨2,1,5,0,2,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-32,-13),.south⟩
def schedule := 0x600700800900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f050051052053054055000001002003004005006000001000001000000000000000001002003000000000001000000000001002003004000001002003004005000001002003004005006000001002003004005006000001002003004005006000001002003004005006000001002003004005

theorem valid : Carrier.Law rule 150 schedule :=
  Lift.checked (k:=149) (rs:=[5, 12, 19, 26, 33, 39, 44, 45, 46, 48, 49, 50, 54, 55, 56, 57, 58, 60, 62, 69]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 5 rule :=
  Lift.compatible (k:=149) (rs:=[5, 12, 19, 26, 33, 39, 44, 45, 46, 48, 49, 50, 54, 55, 56, 57, 58, 60, 62, 69]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 150 schedule 4315 (start 38) gridBound12 := runBound12

theorem grid : Lift.gate 150 16 38 frame split 26135
    (Carrier.stop 150 schedule gridBound12) = true := by decide +kernel

theorem entered : Lift.Entry rule 26135 frame split :=
  Lift.gate_entry valid blank_chain grid

open Balance Reachability

theorem mass : Balance.test ⟨-34,-17,44,32⟩ 75 38 26135
    (Carrier.stop 150 schedule gridBound12) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 26135 ≤ 75 :=
  Balance.measured valid blank_chain mass p

theorem initial : Completion.check (Completion.make rule 75 (by decide) 0 .left) = true :=
  by decide +kernel

theorem every (M : Nat) (h : 75 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 26135 frame ∧
      Highway (fun i => orbit v (26135+i)) (Lift.period 5) (twice frame.unit) :=
  Completion.every (B:=75) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) initial M h

#print axioms bounded
#print axioms every
end Bound12
