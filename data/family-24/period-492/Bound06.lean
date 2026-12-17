import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runBound06 150 0x600700800900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f050000001002003004005006000001002003004005006000001000000000000000000000001002000000000000000000001000001002000001002003004005000001002003004005006000001002003004005006000001002003004005006000001002003004005006000001002003004005 18 "" 16384 2260
#last_grid gridBound06 runBound06

namespace Bound06
def rule := Lift.literal 149 [5, 12, 19, 26, 33, 39, 42, 44, 45, 46, 47, 48, 49, 52, 53, 54, 55, 56, 57, 58, 60, 67, 74]
def split : Second.Split 5 := ⟨2,2,5,0,1,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(11,-15),.east⟩
def schedule := 0x600700800900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f050000001002003004005006000001002003004005006000001000000000000000000000001002000000000000000000001000001002000001002003004005000001002003004005006000001002003004005006000001002003004005006000001002003004005006000001002003004005

theorem valid : Carrier.Law rule 150 schedule :=
  Lift.checked (k:=149) (rs:=[5, 12, 19, 26, 33, 39, 42, 44, 45, 46, 47, 48, 49, 52, 53, 54, 55, 56, 57, 58, 60, 67, 74]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 5 rule :=
  Lift.compatible (k:=149) (rs:=[5, 12, 19, 26, 33, 39, 42, 44, 45, 46, 47, 48, 49, 52, 53, 54, 55, 56, 57, 58, 60, 67, 74]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 150 schedule 2260 (start 18) gridBound06 := runBound06

theorem grid : Lift.gate 150 14 18 frame split 13178
    (Carrier.stop 150 schedule gridBound06) = true := by decide +kernel

theorem entered : Lift.Entry rule 13178 frame split :=
  Lift.gate_entry valid blank_chain grid

open Balance Reachability

theorem mass : Balance.test ⟨-14,-17,27,33⟩ 75 18 13178
    (Carrier.stop 150 schedule gridBound06) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 13178 ≤ 75 :=
  Balance.measured valid blank_chain mass p

theorem initial : Completion.check (Completion.make rule 75 (by decide) 0 .left) = true :=
  by decide +kernel

theorem every (M : Nat) (h : 75 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 13178 frame ∧
      Highway (fun i => orbit v (13178+i)) (Lift.period 5) (twice frame.unit) :=
  Completion.every (B:=75) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) initial M h

#print axioms bounded
#print axioms every
end Bound06
