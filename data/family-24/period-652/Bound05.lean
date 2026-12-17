import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runBound05 206 0x800900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f05005105205305405505605705805905a05b05c05d05e05f06006106206306406506606706806906a06b06c06d06e06f070071072000001002003004005006007008000001002003004005006007000001002000001002000000000000001000001002000001000000001000001002000001002003004000001000000001002003004005006007000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007 14 "" 16384 2394
#last_grid gridBound05 runBound05

namespace Bound05
def rule := Lift.literal 205 [7, 16, 25, 34, 43, 51, 52, 54, 59, 62, 64, 65, 67, 70, 72, 73, 74, 75, 78, 81, 89, 98]
def split : Second.Split 7 := ⟨0,0,5,4,5,2,rfl,rfl,rfl⟩
def frame : Frame := ⟨(14,9),.north⟩
def schedule := 0x800900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f05005105205305405505605705805905a05b05c05d05e05f06006106206306406506606706806906a06b06c06d06e06f070071072000001002003004005006007008000001002003004005006007000001002000001002000000000000001000001002000001000000001000001002000001002003004000001000000001002003004005006007000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007

theorem valid : Carrier.Law rule 206 schedule :=
  Lift.checked (k:=205) (rs:=[7, 16, 25, 34, 43, 51, 52, 54, 59, 62, 64, 65, 67, 70, 72, 73, 74, 75, 78, 81, 89, 98]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 7 rule :=
  Lift.compatible (k:=205) (rs:=[7, 16, 25, 34, 43, 51, 52, 54, 59, 62, 64, 65, 67, 70, 72, 73, 74, 75, 78, 81, 89, 98]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 206 schedule 2394 (start 14) gridBound05 := runBound05

theorem grid : Lift.gate 206 13 14 frame split 20111
    (Carrier.stop 206 schedule gridBound05) = true := by decide +kernel

theorem entered : Lift.Entry rule 20111 frame split :=
  Lift.gate_entry valid blank_chain grid

open Balance Reachability

theorem mass : Balance.test ⟨-10,-23,28,34⟩ 103 14 20111
    (Carrier.stop 206 schedule gridBound05) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 20111 ≤ 103 :=
  Balance.measured valid blank_chain mass p

theorem initial : Completion.check (Completion.make rule 103 (by decide) 0 .left) = true :=
  by decide +kernel

theorem every (M : Nat) (h : 103 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 20111 frame ∧
      Highway (fun i => orbit v (20111+i)) (Lift.period 7) (twice frame.unit) :=
  Completion.every (B:=103) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) initial M h

#print axioms bounded
#print axioms every
end Bound05
