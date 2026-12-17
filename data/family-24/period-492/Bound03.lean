import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runBound03 152 0x600700800900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f050051052053000001002003004005006000001002003004005006007000000000000000001002000000000000000001000001002003000000000001002003004005000001002003004005006000001002003004005006000001002003004005006000001002003004005006000001002003004005 17 "" 16384 3940
#last_grid gridBound03 runBound03

namespace Bound03
def rule := Lift.literal 151 [5, 12, 19, 26, 33, 39, 40, 41, 45, 47, 48, 49, 50, 51, 54, 55, 56, 57, 58, 66, 73]
def split : Second.Split 5 := ⟨2,3,2,0,0,3,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-12,20),.west⟩
def schedule := 0x600700800900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f050051052053000001002003004005006000001002003004005006007000000000000000001002000000000000000001000001002003000000000001002003004005000001002003004005006000001002003004005006000001002003004005006000001002003004005006000001002003004005

theorem valid : Carrier.Law rule 152 schedule :=
  Lift.checked (k:=151) (rs:=[5, 12, 19, 26, 33, 39, 40, 41, 45, 47, 48, 49, 50, 51, 54, 55, 56, 57, 58, 66, 73]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 5 rule :=
  Lift.compatible (k:=151) (rs:=[5, 12, 19, 26, 33, 39, 40, 41, 45, 47, 48, 49, 50, 51, 54, 55, 56, 57, 58, 66, 73]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 152 schedule 3940 (start 17) gridBound03 := runBound03

theorem grid : Lift.gate 152 15 17 frame split 22228
    (Carrier.stop 152 schedule gridBound03) = true := by decide +kernel

theorem entered : Lift.Entry rule 22228 frame split :=
  Lift.gate_entry valid blank_chain grid

open Balance Reachability

theorem mass : Balance.test ⟨-13,-14,32,38⟩ 76 17 22228
    (Carrier.stop 152 schedule gridBound03) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 22228 ≤ 76 :=
  Balance.measured valid blank_chain mass p

theorem initial : Completion.check (Completion.make rule 76 (by decide) 0 .left) = true :=
  by decide +kernel

theorem every (M : Nat) (h : 76 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 22228 frame ∧
      Highway (fun i => orbit v (22228+i)) (Lift.period 5) (twice frame.unit) :=
  Completion.every (B:=76) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) initial M h

#print axioms bounded
#print axioms every
end Bound03
