import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runBound31 164 0x600700800900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f050051052053054055056057000001002003004005006000001002003004005006000001002003004005006007000001000001002003004005000001000000001002003000000000001002000001002003004005000001002003004005006000001002003004005006000001002003004005006000001002003004005006000001002003004005 23 "" 16384 4135
#last_grid gridBound31 runBound31

namespace Bound31
def rule := Lift.literal 163 [5, 12, 19, 26, 33, 39, 42, 43, 44, 48, 49, 51, 57, 59, 67, 74, 81]
def split : Second.Split 5 := ⟨1,1,1,1,2,4,rfl,rfl,rfl⟩
def frame : Frame := ⟨(15,18),.north⟩
def schedule := 0x600700800900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f050051052053054055056057000001002003004005006000001002003004005006000001002003004005006007000001000001002003004005000001000000001002003000000000001002000001002003004005000001002003004005006000001002003004005006000001002003004005006000001002003004005006000001002003004005

theorem valid : Carrier.Law rule 164 schedule :=
  Lift.checked (k:=163) (rs:=[5, 12, 19, 26, 33, 39, 42, 43, 44, 48, 49, 51, 57, 59, 67, 74, 81]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 5 rule :=
  Lift.compatible (k:=163) (rs:=[5, 12, 19, 26, 33, 39, 42, 43, 44, 48, 49, 51, 57, 59, 67, 74, 81]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 164 schedule 4135 (start 23) gridBound31 := runBound31

theorem grid : Lift.gate 164 14 23 frame split 25185
    (Carrier.stop 164 schedule gridBound31) = true := by decide +kernel

theorem entered : Lift.Entry rule 25185 frame split :=
  Lift.gate_entry valid blank_chain grid

open Balance Reachability

theorem mass : Balance.test ⟨-19,-26,38,47⟩ 82 23 25185
    (Carrier.stop 164 schedule gridBound31) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 25185 ≤ 82 :=
  Balance.measured valid blank_chain mass p

theorem initial : Completion.check (Completion.make rule 82 (by decide) 0 .left) = true :=
  by decide +kernel

theorem every (M : Nat) (h : 82 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 25185 frame ∧
      Highway (fun i => orbit v (25185+i)) (Lift.period 5) (twice frame.unit) :=
  Completion.every (B:=82) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) initial M h

#print axioms bounded
#print axioms every
end Bound31
