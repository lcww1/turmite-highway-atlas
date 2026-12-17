import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runBound33 172 0x700800900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f05005105205305405505605705805905a05b05c05d05e05f060061062063000001002003004005006007000000001000000001002003004000000001002000001000001000001002000000001002003000001002003004005006000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006 20 "" 16384 3205
#last_grid gridBound33 runBound33

namespace Bound33
def rule := Lift.literal 171 [6, 14, 22, 30, 38, 45, 49, 50, 53, 55, 57, 60, 61, 66, 67, 69, 70, 78]
def split : Second.Split 6 := ⟨0,4,5,3,0,1,rfl,rfl,rfl⟩
def frame : Frame := ⟨(11,20),.north⟩
def schedule := 0x700800900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f05005105205305405505605705805905a05b05c05d05e05f060061062063000001002003004005006007000000001000000001002003004000000001002000001000001000001002000000001002003000001002003004005006000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006

theorem valid : Carrier.Law rule 172 schedule :=
  Lift.checked (k:=171) (rs:=[6, 14, 22, 30, 38, 45, 49, 50, 53, 55, 57, 60, 61, 66, 67, 69, 70, 78]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 6 rule :=
  Lift.compatible (k:=171) (rs:=[6, 14, 22, 30, 38, 45, 49, 50, 53, 55, 57, 60, 61, 66, 67, 69, 70, 78]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 172 schedule 3205 (start 20) gridBound33 := runBound33

theorem grid : Lift.gate 172 13 20 frame split 23205
    (Carrier.stop 172 schedule gridBound33) = true := by decide +kernel

theorem entered : Lift.Entry rule 23205 frame split :=
  Lift.gate_entry valid blank_chain grid

open Balance Reachability

theorem mass : Balance.test ⟨-16,-12,33,34⟩ 86 20 23205
    (Carrier.stop 172 schedule gridBound33) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 23205 ≤ 86 :=
  Balance.measured valid blank_chain mass p

theorem initial : Completion.check (Completion.make rule 86 (by decide) 0 .left) = true :=
  by decide +kernel

theorem every (M : Nat) (h : 86 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 23205 frame ∧
      Highway (fun i => orbit v (23205+i)) (Lift.period 6) (twice frame.unit) :=
  Completion.every (B:=86) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) initial M h

#print axioms bounded
#print axioms every
end Bound33
