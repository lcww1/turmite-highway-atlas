import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runBound20 168 0x600700800900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f050051052053054055056057058059000001002003004005006000001002003004005006000001002003004005006000001000001002003000001000001000000000000000001000001000000000000000001002003004005006000001002003004005006000001002003004005006000001002003004005006000001002003004005006000001002003004005 23 "" 16384 3945
#last_grid gridBound20 runBound20

namespace Bound20
def rule := Lift.literal 167 [5, 12, 19, 26, 33, 40, 41, 42, 43, 44, 46, 48, 49, 50, 51, 52, 54, 56, 60, 62, 69, 76, 83]
def split : Second.Split 5 := ⟨2,0,3,0,3,2,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-16,-3),.south⟩
def schedule := 0x600700800900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f050051052053054055056057058059000001002003004005006000001002003004005006000001002003004005006000001000001002003000001000001000000000000000001000001000000000000000001002003004005006000001002003004005006000001002003004005006000001002003004005006000001002003004005006000001002003004005

theorem valid : Carrier.Law rule 168 schedule :=
  Lift.checked (k:=167) (rs:=[5, 12, 19, 26, 33, 40, 41, 42, 43, 44, 46, 48, 49, 50, 51, 52, 54, 56, 60, 62, 69, 76, 83]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 5 rule :=
  Lift.compatible (k:=167) (rs:=[5, 12, 19, 26, 33, 40, 41, 42, 43, 44, 46, 48, 49, 50, 51, 52, 54, 56, 60, 62, 69, 76, 83]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 168 schedule 3945 (start 23) gridBound20 := runBound20

theorem grid : Lift.gate 168 22 23 frame split 22363
    (Carrier.stop 168 schedule gridBound20) = true := by decide +kernel

theorem entered : Lift.Entry rule 22363 frame split :=
  Lift.gate_entry valid blank_chain grid

open Balance Reachability

theorem mass : Balance.test ⟨-19,-13,43,33⟩ 84 23 22363
    (Carrier.stop 168 schedule gridBound20) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 22363 ≤ 84 :=
  Balance.measured valid blank_chain mass p

theorem initial : Completion.check (Completion.make rule 84 (by decide) 0 .left) = true :=
  by decide +kernel

theorem every (M : Nat) (h : 84 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 22363 frame ∧
      Highway (fun i => orbit v (22363+i)) (Lift.period 5) (twice frame.unit) :=
  Completion.every (B:=84) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) initial M h

#print axioms bounded
#print axioms every
end Bound20
