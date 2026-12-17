import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runBound62 164 0x700800900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f05005105205305405505605705805905a05b000001002003004005006007000000001002000000001000000001000001000000001002003000001002000000000001002003004005006007008009000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006 18 "" 16384 2685
#last_grid gridBound62 runBound62

namespace Bound62
def rule := Lift.literal 163 [6, 14, 22, 30, 38, 48, 49, 50, 53, 57, 58, 60, 62, 63, 65, 66, 69, 70, 78]
def split : Second.Split 6 := ⟨2,1,0,1,3,6,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-9,21),.west⟩
def schedule := 0x700800900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f05005105205305405505605705805905a05b000001002003004005006007000000001002000000001000000001000001000000001002003000001002000000000001002003004005006007008009000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006

theorem valid : Carrier.Law rule 164 schedule :=
  Lift.checked (k:=163) (rs:=[6, 14, 22, 30, 38, 48, 49, 50, 53, 57, 58, 60, 62, 63, 65, 66, 69, 70, 78]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 6 rule :=
  Lift.compatible (k:=163) (rs:=[6, 14, 22, 30, 38, 48, 49, 50, 53, 57, 58, 60, 62, 63, 65, 66, 69, 70, 78]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 164 schedule 2685 (start 18) gridBound62 := runBound62

theorem grid : Lift.gate 164 15 18 frame split 19274
    (Carrier.stop 164 schedule gridBound62) = true := by decide +kernel

theorem entered : Lift.Entry rule 19274 frame split :=
  Lift.gate_entry valid blank_chain grid

open Balance Reachability

theorem mass : Balance.test ⟨-14,-10,28,35⟩ 82 18 19274
    (Carrier.stop 164 schedule gridBound62) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 19274 ≤ 82 :=
  Balance.measured valid blank_chain mass p

theorem initial : Completion.check (Completion.make rule 82 (by decide) 0 .left) = true :=
  by decide +kernel

theorem every (M : Nat) (h : 82 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 19274 frame ∧
      Highway (fun i => orbit v (19274+i)) (Lift.period 6) (twice frame.unit) :=
  Completion.every (B:=82) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) initial M h

#print axioms bounded
#print axioms every
end Bound62
