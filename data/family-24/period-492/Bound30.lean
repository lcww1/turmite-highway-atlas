import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runBound30 182 0x600700800900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f05005105205305405505605705805905a05b05c05d05e05f060000001002003004005006000001002003004005006000001002003004005006000001002003004005000001002003004005006000001000001000001002000001002003000000000000000000001002003004005006000001002003004005006000001002003004005006000001002003004005006000001002003004005006000001002003004005 26 "" 16384 7745
#last_grid gridBound30 runBound30

namespace Bound30
def rule := Lift.literal 181 [5, 12, 19, 26, 33, 40, 41, 42, 43, 44, 45, 49, 52, 54, 56, 63, 69, 76, 83, 90]
def split : Second.Split 5 := ⟨1,1,0,1,2,5,rfl,rfl,rfl⟩
def frame : Frame := ⟨(18,-20),.east⟩
def schedule := 0x600700800900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f05005105205305405505605705805905a05b05c05d05e05f060000001002003004005006000001002003004005006000001002003004005006000001002003004005000001002003004005006000001000001000001002000001002003000000000000000000001002003004005006000001002003004005006000001002003004005006000001002003004005006000001002003004005006000001002003004005

theorem valid : Carrier.Law rule 182 schedule :=
  Lift.checked (k:=181) (rs:=[5, 12, 19, 26, 33, 40, 41, 42, 43, 44, 45, 49, 52, 54, 56, 63, 69, 76, 83, 90]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 5 rule :=
  Lift.compatible (k:=181) (rs:=[5, 12, 19, 26, 33, 40, 41, 42, 43, 44, 45, 49, 52, 54, 56, 63, 69, 76, 83, 90]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 182 schedule 7745 (start 26) gridBound30 := runBound30

theorem grid : Lift.gate 182 21 26 frame split 43636
    (Carrier.stop 182 schedule gridBound30) = true := by decide +kernel

theorem entered : Lift.Entry rule 43636 frame split :=
  Lift.gate_entry valid blank_chain grid

open Balance Reachability

theorem mass : Balance.test ⟨-22,-29,42,57⟩ 91 26 43636
    (Carrier.stop 182 schedule gridBound30) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 43636 ≤ 91 :=
  Balance.measured valid blank_chain mass p

theorem initial : Completion.check (Completion.make rule 91 (by decide) 0 .left) = true :=
  by decide +kernel

theorem every (M : Nat) (h : 91 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 43636 frame ∧
      Highway (fun i => orbit v (43636+i)) (Lift.period 5) (twice frame.unit) :=
  Completion.every (B:=91) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) initial M h

#print axioms bounded
#print axioms every
end Bound30
