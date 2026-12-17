import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runBound09 190 0x600700800900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f05005105205305405505605705805905a05b05c05d05e05f06006106206306406506606706806906a000001002003004005006000001002003004005006000001002003004005006000001002003004005006007008000000001002003004000001000001000000001002003004005006000000001002003004005000001002003004005006000001002003004005006000001002003004005006000001002003004005006000001002003004005 22 "" 16384 4133
#last_grid gridBound09 runBound09

namespace Bound09
def rule := Lift.literal 189 [5, 12, 19, 26, 33, 39, 40, 47, 48, 50, 52, 57, 58, 67, 74, 81, 88]
def split : Second.Split 5 := ⟨2,2,2,0,1,3,rfl,rfl,rfl⟩
def frame : Frame := ⟨(16,-18),.east⟩
def schedule := 0x600700800900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f05005105205305405505605705805905a05b05c05d05e05f06006106206306406506606706806906a000001002003004005006000001002003004005006000001002003004005006000001002003004005006007008000000001002003004000001000001000000001002003004005006000000001002003004005000001002003004005006000001002003004005006000001002003004005006000001002003004005006000001002003004005

theorem valid : Carrier.Law rule 190 schedule :=
  Lift.checked (k:=189) (rs:=[5, 12, 19, 26, 33, 39, 40, 47, 48, 50, 52, 57, 58, 67, 74, 81, 88]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 5 rule :=
  Lift.compatible (k:=189) (rs:=[5, 12, 19, 26, 33, 39, 40, 47, 48, 50, 52, 57, 58, 67, 74, 81, 88]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 190 schedule 4133 (start 22) gridBound09 := runBound09

theorem grid : Lift.gate 190 19 22 frame split 27936
    (Carrier.stop 190 schedule gridBound09) = true := by decide +kernel

theorem entered : Lift.Entry rule 27936 frame split :=
  Lift.gate_entry valid blank_chain grid

open Balance Reachability

theorem mass : Balance.test ⟨-18,-25,36,44⟩ 95 22 27936
    (Carrier.stop 190 schedule gridBound09) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 27936 ≤ 95 :=
  Balance.measured valid blank_chain mass p

theorem initial : Completion.check (Completion.make rule 95 (by decide) 0 .left) = true :=
  by decide +kernel

theorem every (M : Nat) (h : 95 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 27936 frame ∧
      Highway (fun i => orbit v (27936+i)) (Lift.period 5) (twice frame.unit) :=
  Completion.every (B:=95) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) initial M h

#print axioms bounded
#print axioms every
end Bound09
