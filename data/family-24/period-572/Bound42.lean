import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runBound42 160 0x700800900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f050051052053054055056057000001002003004005006007008000001002003004005000000000000000000001000000001000001000001002003004005000001002003004005006000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006 22 "" 16384 2906
#last_grid gridBound42 runBound42

namespace Bound42
def rule := Lift.literal 159 [6, 14, 22, 30, 38, 45, 51, 53, 55, 56, 58, 59, 60, 61, 62, 63, 69, 78]
def split : Second.Split 6 := ⟨2,3,6,1,1,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(11,-15),.east⟩
def schedule := 0x700800900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f050051052053054055056057000001002003004005006007008000001002003004005000000000000000000001000000001000001000001002003004005000001002003004005006000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006

theorem valid : Carrier.Law rule 160 schedule :=
  Lift.checked (k:=159) (rs:=[6, 14, 22, 30, 38, 45, 51, 53, 55, 56, 58, 59, 60, 61, 62, 63, 69, 78]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 6 rule :=
  Lift.compatible (k:=159) (rs:=[6, 14, 22, 30, 38, 45, 51, 53, 55, 56, 58, 59, 60, 61, 62, 63, 69, 78]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 160 schedule 2906 (start 22) gridBound42 := runBound42

theorem grid : Lift.gate 160 14 22 frame split 21098
    (Carrier.stop 160 schedule gridBound42) = true := by decide +kernel

theorem entered : Lift.Entry rule 21098 frame split :=
  Lift.gate_entry valid blank_chain grid

open Balance Reachability

theorem mass : Balance.test ⟨-18,-17,31,36⟩ 80 22 21098
    (Carrier.stop 160 schedule gridBound42) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 21098 ≤ 80 :=
  Balance.measured valid blank_chain mass p

theorem initial : Completion.check (Completion.make rule 80 (by decide) 0 .left) = true :=
  by decide +kernel

theorem every (M : Nat) (h : 80 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 21098 frame ∧
      Highway (fun i => orbit v (21098+i)) (Lift.period 6) (twice frame.unit) :=
  Completion.every (B:=80) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) initial M h

#print axioms bounded
#print axioms every
end Bound42
