import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runBound17 202 0x800900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f05005105205305405505605705805905a05b05c05d05e05f06006106206306406506606706806906a06b06c06d06e000001002003004005006007008000001002003004005006007008009000000000000000000001000000001000001002000000001000001002000000000001002003004000000000001002003004005006007000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007 11 "" 16384 1337
#last_grid gridBound17 runBound17

namespace Bound17
def rule := Lift.literal 201 [7, 16, 25, 34, 43, 51, 52, 53, 58, 59, 60, 63, 65, 66, 69, 71, 72, 74, 75, 76, 77, 78, 79, 89, 98]
def split : Second.Split 7 := ⟨4,3,6,0,2,1,rfl,rfl,rfl⟩
def frame : Frame := ⟨(18,-6),.east⟩
def schedule := 0x800900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f05005105205305405505605705805905a05b05c05d05e05f06006106206306406506606706806906a06b06c06d06e000001002003004005006007008000001002003004005006007008009000000000000000000001000000001000001002000000001000001002000000000001002003004000000000001002003004005006007000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007

theorem valid : Carrier.Law rule 202 schedule :=
  Lift.checked (k:=201) (rs:=[7, 16, 25, 34, 43, 51, 52, 53, 58, 59, 60, 63, 65, 66, 69, 71, 72, 74, 75, 76, 77, 78, 79, 89, 98]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 7 rule :=
  Lift.compatible (k:=201) (rs:=[7, 16, 25, 34, 43, 51, 52, 53, 58, 59, 60, 63, 65, 66, 69, 71, 72, 74, 75, 76, 77, 78, 79, 89, 98]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 202 schedule 1337 (start 11) gridBound17 := runBound17

theorem grid : Lift.gate 202 19 11 frame split 11896
    (Carrier.stop 202 schedule gridBound17) = true := by decide +kernel

theorem entered : Lift.Entry rule 11896 frame split :=
  Lift.gate_entry valid blank_chain grid

open Balance Reachability

theorem mass : Balance.test ⟨-7,-13,29,26⟩ 101 11 11896
    (Carrier.stop 202 schedule gridBound17) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 11896 ≤ 101 :=
  Balance.measured valid blank_chain mass p

theorem initial : Completion.check (Completion.make rule 101 (by decide) 0 .left) = true :=
  by decide +kernel

theorem every (M : Nat) (h : 101 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 11896 frame ∧
      Highway (fun i => orbit v (11896+i)) (Lift.period 7) (twice frame.unit) :=
  Completion.every (B:=101) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) initial M h

#print axioms bounded
#print axioms every
end Bound17
