import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runBound24 158 0x600700800900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f050051052053054055056000001002003004005006000001002003004005000001000001002003000000000001000001000000000001000001000000000001000000000001002003004005000001002003004005006000001002003004005006000001002003004005006000001002003004005006000001002003004005 16 "" 16384 3410
#last_grid gridBound24 runBound24

namespace Bound24
def rule := Lift.literal 157 [5, 12, 19, 26, 33, 39, 40, 41, 43, 44, 45, 47, 49, 50, 51, 53, 55, 56, 57, 61, 63, 69, 76]
def split : Second.Split 5 := ⟨1,3,5,1,0,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(12,13),.north⟩
def schedule := 0x600700800900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f050051052053054055056000001002003004005006000001002003004005000001000001002003000000000001000001000000000001000001000000000001000000000001002003004005000001002003004005006000001002003004005006000001002003004005006000001002003004005006000001002003004005

theorem valid : Carrier.Law rule 158 schedule :=
  Lift.checked (k:=157) (rs:=[5, 12, 19, 26, 33, 39, 40, 41, 43, 44, 45, 47, 49, 50, 51, 53, 55, 56, 57, 61, 63, 69, 76]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 5 rule :=
  Lift.compatible (k:=157) (rs:=[5, 12, 19, 26, 33, 39, 40, 41, 43, 44, 45, 47, 49, 50, 51, 53, 55, 56, 57, 61, 63, 69, 76]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 158 schedule 3410 (start 16) gridBound24 := runBound24

theorem grid : Lift.gate 158 13 16 frame split 17803
    (Carrier.stop 158 schedule gridBound24) = true := by decide +kernel

theorem entered : Lift.Entry rule 17803 frame split :=
  Lift.gate_entry valid blank_chain grid

open Balance Reachability

theorem mass : Balance.test ⟨-12,-25,27,40⟩ 79 16 17803
    (Carrier.stop 158 schedule gridBound24) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 17803 ≤ 79 :=
  Balance.measured valid blank_chain mass p

theorem initial : Completion.check (Completion.make rule 79 (by decide) 0 .left) = true :=
  by decide +kernel

theorem every (M : Nat) (h : 79 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 17803 frame ∧
      Highway (fun i => orbit v (17803+i)) (Lift.period 5) (twice frame.unit) :=
  Completion.every (B:=79) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) initial M h

#print axioms bounded
#print axioms every
end Bound24
