import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runBound01 154 0x600700800900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f050051052000001002003004005006000001002003004005000001000001000000001000001000000001000000000001000000000001000001002000001002003004005006000001002003004005006000001002003004005006000001002003004005006000001002003004005006000001002003004005 20 "" 16384 3947
#last_grid gridBound01 runBound01

namespace Bound01
def rule := Lift.literal 153 [5, 12, 19, 26, 33, 40, 43, 45, 46, 47, 49, 50, 51, 53, 54, 56, 58, 59, 61, 63, 69, 76]
def split : Second.Split 5 := ⟨0,0,1,2,3,4,rfl,rfl,rfl⟩
def frame : Frame := ⟨(8,-18),.east⟩
def schedule := 0x600700800900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f050051052000001002003004005006000001002003004005000001000001000000001000001000000001000000000001000000000001000001002000001002003004005006000001002003004005006000001002003004005006000001002003004005006000001002003004005006000001002003004005

theorem valid : Carrier.Law rule 154 schedule :=
  Lift.checked (k:=153) (rs:=[5, 12, 19, 26, 33, 40, 43, 45, 46, 47, 49, 50, 51, 53, 54, 56, 58, 59, 61, 63, 69, 76]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 5 rule :=
  Lift.compatible (k:=153) (rs:=[5, 12, 19, 26, 33, 40, 43, 45, 46, 47, 49, 50, 51, 53, 54, 56, 58, 59, 61, 63, 69, 76]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 154 schedule 3947 (start 20) gridBound01 := runBound01

theorem grid : Lift.gate 154 15 20 frame split 22796
    (Carrier.stop 154 schedule gridBound01) = true := by decide +kernel

theorem entered : Lift.Entry rule 22796 frame split :=
  Lift.gate_entry valid blank_chain grid

open Balance Reachability

theorem mass : Balance.test ⟨-16,-21,32,38⟩ 77 20 22796
    (Carrier.stop 154 schedule gridBound01) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 22796 ≤ 77 :=
  Balance.measured valid blank_chain mass p

theorem initial : Completion.check (Completion.make rule 77 (by decide) 0 .left) = true :=
  by decide +kernel

theorem every (M : Nat) (h : 77 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 22796 frame ∧
      Highway (fun i => orbit v (22796+i)) (Lift.period 5) (twice frame.unit) :=
  Completion.every (B:=77) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) initial M h

#print axioms bounded
#print axioms every
end Bound01
