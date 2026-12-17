import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runBound00 136 0x600700800900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d000000001000001002000001002003004000000000000001002000001000001002003000001002003004005006000001002003004005006000001002003004005006000001002003004005006000001002003004005006000001002003004005 22 "" 16384 1563
#last_grid gridBound00 runBound00

namespace Bound00
def rule := Lift.literal 135 [5, 12, 19, 26, 33, 40, 44, 46, 49, 50, 51, 52, 57, 60, 62, 63]
def split : Second.Split 5 := ⟨2,3,5,0,0,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-15,-1),.west⟩
def schedule := 0x600700800900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d000000001000001002000001002003004000000000000001002000001000001002003000001002003004005006000001002003004005006000001002003004005006000001002003004005006000001002003004005006000001002003004005

theorem valid : Carrier.Law rule 136 schedule :=
  Lift.checked (k:=135) (rs:=[5, 12, 19, 26, 33, 40, 44, 46, 49, 50, 51, 52, 57, 60, 62, 63]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 5 rule :=
  Lift.compatible (k:=135) (rs:=[5, 12, 19, 26, 33, 40, 44, 46, 49, 50, 51, 52, 57, 60, 62, 63]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 136 schedule 1563 (start 22) gridBound00 := runBound00

theorem grid : Lift.gate 136 24 22 frame split 11762
    (Carrier.stop 136 schedule gridBound00) = true := by decide +kernel

theorem entered : Lift.Entry rule 11762 frame split :=
  Lift.gate_entry valid blank_chain grid

open Balance Reachability

theorem mass : Balance.test ⟨-18,-19,31,31⟩ 68 22 11762
    (Carrier.stop 136 schedule gridBound00) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 11762 ≤ 68 :=
  Balance.measured valid blank_chain mass p

theorem initial : Completion.check (Completion.make rule 68 (by decide) 0 .left) = true :=
  by decide +kernel

theorem every (M : Nat) (h : 68 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 11762 frame ∧
      Highway (fun i => orbit v (11762+i)) (Lift.period 5) (twice frame.unit) :=
  Completion.every (B:=68) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) initial M h

#print axioms bounded
#print axioms every
end Bound00
