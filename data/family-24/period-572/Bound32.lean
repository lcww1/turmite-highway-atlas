import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runBound32 212 0x700800900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f05005105205305405505605705805905a05b05c05d05e05f06006106206306406506606706806906a06b06c06d06e06f070071072073000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006000000000000001000001000000001000000000000000000001002003000001002003004000001000001002003004005006000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006 24 "" 16384 4118
#last_grid gridBound32 runBound32

namespace Bound32
def rule := Lift.literal 211 [6, 14, 22, 30, 38, 45, 47, 52, 56, 57, 58, 59, 60, 61, 63, 64, 66, 68, 69, 70, 71, 78, 86, 94, 102]
def split : Second.Split 6 := ⟨0,4,4,3,0,2,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-17,-6),.south⟩
def schedule := 0x700800900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f05005105205305405505605705805905a05b05c05d05e05f06006106206306406506606706806906a06b06c06d06e06f070071072073000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006000000000000001000001000000001000000000000000000001002003000001002003004000001000001002003004005006000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006

theorem valid : Carrier.Law rule 212 schedule :=
  Lift.checked (k:=211) (rs:=[6, 14, 22, 30, 38, 45, 47, 52, 56, 57, 58, 59, 60, 61, 63, 64, 66, 68, 69, 70, 71, 78, 86, 94, 102]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 6 rule :=
  Lift.compatible (k:=211) (rs:=[6, 14, 22, 30, 38, 45, 47, 52, 56, 57, 58, 59, 60, 61, 63, 64, 66, 68, 69, 70, 71, 78, 86, 94, 102]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 212 schedule 4118 (start 24) gridBound32 := runBound32

theorem grid : Lift.gate 212 17 24 frame split 26473
    (Carrier.stop 212 schedule gridBound32) = true := by decide +kernel

theorem entered : Lift.Entry rule 26473 frame split :=
  Lift.gate_entry valid blank_chain grid

open Balance Reachability

theorem mass : Balance.test ⟨-20,-11,37,33⟩ 106 24 26473
    (Carrier.stop 212 schedule gridBound32) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 26473 ≤ 106 :=
  Balance.measured valid blank_chain mass p

theorem initial : Completion.check (Completion.make rule 106 (by decide) 0 .left) = true :=
  by decide +kernel

theorem every (M : Nat) (h : 106 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 26473 frame ∧
      Highway (fun i => orbit v (26473+i)) (Lift.period 6) (twice frame.unit) :=
  Completion.every (B:=106) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) initial M h

#print axioms bounded
#print axioms every
end Bound32
