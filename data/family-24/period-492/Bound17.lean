import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runBound17 188 0x600700800900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f05005105205305405505605705805905a05b05c05d05e05f060061062063064065066000001002003004005006000001002003004005006000001002003004005006000001002003004005006000000000001002003004000000000000001000000001000000000000000000000000000001002003004005000001002003004005006000001002003004005006000001002003004005006000001002003004005006000001002003004005 22 "" 16384 4871
#last_grid gridBound17 runBound17

namespace Bound17
def rule := Lift.literal 187 [5, 12, 19, 26, 33, 39, 40, 41, 42, 43, 44, 45, 46, 47, 49, 50, 52, 53, 54, 55, 60, 61, 62, 69, 76, 83, 90]
def split : Second.Split 5 := ⟨2,1,0,0,2,5,rfl,rfl,rfl⟩
def frame : Frame := ⟨(12,-16),.east⟩
def schedule := 0x600700800900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f05005105205305405505605705805905a05b05c05d05e05f060061062063064065066000001002003004005006000001002003004005006000001002003004005006000001002003004005006000000000001002003004000000000000001000000001000000000000000000000000000001002003004005000001002003004005006000001002003004005006000001002003004005006000001002003004005006000001002003004005

theorem valid : Carrier.Law rule 188 schedule :=
  Lift.checked (k:=187) (rs:=[5, 12, 19, 26, 33, 39, 40, 41, 42, 43, 44, 45, 46, 47, 49, 50, 52, 53, 54, 55, 60, 61, 62, 69, 76, 83, 90]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 5 rule :=
  Lift.compatible (k:=187) (rs:=[5, 12, 19, 26, 33, 39, 40, 41, 42, 43, 44, 45, 46, 47, 49, 50, 52, 53, 54, 55, 60, 61, 62, 69, 76, 83, 90]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 188 schedule 4871 (start 22) gridBound17 := runBound17

theorem grid : Lift.gate 188 15 22 frame split 22588
    (Carrier.stop 188 schedule gridBound17) = true := by decide +kernel

theorem entered : Lift.Entry rule 22588 frame split :=
  Lift.gate_entry valid blank_chain grid

open Balance Reachability

theorem mass : Balance.test ⟨-18,-19,32,35⟩ 94 22 22588
    (Carrier.stop 188 schedule gridBound17) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 22588 ≤ 94 :=
  Balance.measured valid blank_chain mass p

theorem initial : Completion.check (Completion.make rule 94 (by decide) 0 .left) = true :=
  by decide +kernel

theorem every (M : Nat) (h : 94 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 22588 frame ∧
      Highway (fun i => orbit v (22588+i)) (Lift.period 5) (twice frame.unit) :=
  Completion.every (B:=94) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) initial M h

#print axioms bounded
#print axioms every
end Bound17
