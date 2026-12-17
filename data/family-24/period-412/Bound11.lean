import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runBound11 182 0x500600700800900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f05005105205305405505605705805905a05b05c05d05e05f060000001000001002003004000001002003004005000001002003004005000001002003004005000001002003004005000001002003004000000001000001000000001002003004005006007008000000001000001000001002003004000001002003004005000001002003004005000001002003004005000001002003004005000001002003004 28 "" 16384 10613
#last_grid gridBound11 runBound11

namespace Bound11
def rule := Lift.literal 181 [4, 10, 16, 22, 28, 33, 35, 37, 38, 47, 48, 50, 52, 53, 58, 64, 70, 76, 82, 87, 89]
def split : Second.Split 4 := ⟨1,0,3,0,2,1,rfl,rfl,rfl⟩
def frame : Frame := ⟨(18,-30),.east⟩
def schedule := 0x500600700800900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f05005105205305405505605705805905a05b05c05d05e05f060000001000001002003004000001002003004005000001002003004005000001002003004005000001002003004005000001002003004000000001000001000000001002003004005006007008000000001000001000001002003004000001002003004005000001002003004005000001002003004005000001002003004005000001002003004

theorem valid : Carrier.Law rule 182 schedule :=
  Lift.checked (k:=181) (rs:=[4, 10, 16, 22, 28, 33, 35, 37, 38, 47, 48, 50, 52, 53, 58, 64, 70, 76, 82, 87, 89]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 4 rule :=
  Lift.compatible (k:=181) (rs:=[4, 10, 16, 22, 28, 33, 35, 37, 38, 47, 48, 50, 52, 53, 58, 64, 70, 76, 82, 87, 89]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 182 schedule 10613 (start 28) gridBound11 := runBound11

theorem grid : Lift.gate 182 41 28 frame split 56568
    (Carrier.stop 182 schedule gridBound11) = true := by decide +kernel

theorem entered : Lift.Entry rule 56568 frame split :=
  Lift.gate_entry valid blank_chain grid

open Balance Reachability

theorem mass : Balance.test ⟨-24,-59,44,82⟩ 91 28 56568
    (Carrier.stop 182 schedule gridBound11) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 56568 ≤ 91 :=
  Balance.measured valid blank_chain mass p

theorem initial : Completion.check (Completion.make rule 91 (by decide) 0 .left) = true :=
  by decide +kernel

theorem every (M : Nat) (h : 91 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 56568 frame ∧
      Highway (fun i => orbit v (56568+i)) (Lift.period 4) (twice frame.unit) :=
  Completion.every (B:=91) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) initial M h

#print axioms bounded
#print axioms every
end Bound11
