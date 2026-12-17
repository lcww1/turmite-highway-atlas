import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runBound41 170 0x700800900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f05005105205305405505605705805905a05b05c05d05e05f060061000001002003004005006000001000000000001000000000001000000001000001002003004005006007000001002003000000001002003004005006000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006 12 "" 16384 2656
#last_grid gridBound41 runBound41

namespace Bound41
def rule := Lift.literal 169 [6, 14, 22, 30, 38, 45, 46, 50, 58, 60, 61, 63, 64, 65, 67, 68, 69, 71, 78]
def split : Second.Split 6 := ⟨1,0,6,2,4,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(19,-11),.east⟩
def schedule := 0x700800900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f05005105205305405505605705805905a05b05c05d05e05f060061000001002003004005006000001000000000001000000000001000000001000001002003004005006007000001002003000000001002003004005006000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006

theorem valid : Carrier.Law rule 170 schedule :=
  Lift.checked (k:=169) (rs:=[6, 14, 22, 30, 38, 45, 46, 50, 58, 60, 61, 63, 64, 65, 67, 68, 69, 71, 78]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 6 rule :=
  Lift.compatible (k:=169) (rs:=[6, 14, 22, 30, 38, 45, 46, 50, 58, 60, 61, 63, 64, 65, 67, 68, 69, 71, 78]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 170 schedule 2656 (start 12) gridBound41 := runBound41

theorem grid : Lift.gate 170 19 12 frame split 19706
    (Carrier.stop 170 schedule gridBound41) = true := by decide +kernel

theorem entered : Lift.Entry rule 19706 frame split :=
  Lift.gate_entry valid blank_chain grid

open Balance Reachability

theorem mass : Balance.test ⟨-8,-18,30,33⟩ 85 12 19706
    (Carrier.stop 170 schedule gridBound41) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 19706 ≤ 85 :=
  Balance.measured valid blank_chain mass p

theorem initial : Completion.check (Completion.make rule 85 (by decide) 0 .left) = true :=
  by decide +kernel

theorem every (M : Nat) (h : 85 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 19706 frame ∧
      Highway (fun i => orbit v (19706+i)) (Lift.period 6) (twice frame.unit) :=
  Completion.every (B:=85) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) initial M h

#print axioms bounded
#print axioms every
end Bound41
