import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runBound17 172 0x700800900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f05005105205305405505605705805905a05b05c05d05e05f060061062063000001002003004005006007008000001002003004005006000001000000000001000000000000001000000001002000001000001002003004005006000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006 17 "" 16384 3872
#last_grid gridBound17 runBound17

namespace Bound17
def rule := Lift.literal 171 [6, 14, 22, 30, 38, 45, 47, 50, 51, 53, 54, 55, 56, 58, 59, 60, 62, 69, 78]
def split : Second.Split 6 := ⟨3,2,3,0,2,3,rfl,rfl,rfl⟩
def frame : Frame := ⟨(11,-19),.east⟩
def schedule := 0x700800900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f05005105205305405505605705805905a05b05c05d05e05f060061062063000001002003004005006007008000001002003004005006000001000000000001000000000000001000000001002000001000001002003004005006000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006

theorem valid : Carrier.Law rule 172 schedule :=
  Lift.checked (k:=171) (rs:=[6, 14, 22, 30, 38, 45, 47, 50, 51, 53, 54, 55, 56, 58, 59, 60, 62, 69, 78]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 6 rule :=
  Lift.compatible (k:=171) (rs:=[6, 14, 22, 30, 38, 45, 47, 50, 51, 53, 54, 55, 56, 58, 59, 60, 62, 69, 78]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 172 schedule 3872 (start 17) gridBound17 := runBound17

theorem grid : Lift.gate 172 15 17 frame split 26934
    (Carrier.stop 172 schedule gridBound17) = true := by decide +kernel

theorem entered : Lift.Entry rule 26934 frame split :=
  Lift.gate_entry valid blank_chain grid

open Balance Reachability

theorem mass : Balance.test ⟨-13,-22,31,45⟩ 86 17 26934
    (Carrier.stop 172 schedule gridBound17) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 26934 ≤ 86 :=
  Balance.measured valid blank_chain mass p

theorem initial : Completion.check (Completion.make rule 86 (by decide) 0 .left) = true :=
  by decide +kernel

theorem every (M : Nat) (h : 86 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 26934 frame ∧
      Highway (fun i => orbit v (26934+i)) (Lift.period 6) (twice frame.unit) :=
  Completion.every (B:=86) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) initial M h

#print axioms bounded
#print axioms every
end Bound17
