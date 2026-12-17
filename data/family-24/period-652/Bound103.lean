import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runBound103 208 0x800900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f05005105205305405505605705805905a05b05c05d05e05f06006106206306406506606706806906a06b06c06d06e06f070071072073074000001002003004005006007008000001002003004005006007000001002000001002000000001000000000000000001002000001002003000000000000000000001000001002000001002003004005006007000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007 15 "" 16384 2791
#last_grid gridBound103 runBound103

namespace Bound103
def rule := Lift.literal 207 [7, 16, 25, 34, 43, 51, 54, 56, 57, 58, 59, 60, 61, 65, 68, 69, 70, 71, 72, 74, 75, 78, 81, 89, 98]
def split : Second.Split 7 := ⟨2,0,7,2,5,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-5,17),.west⟩
def schedule := 0x800900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f05005105205305405505605705805905a05b05c05d05e05f06006106206306406506606706806906a06b06c06d06e06f070071072073074000001002003004005006007008000001002003004005006007000001002000001002000000001000000000000000001002000001002003000000000000000000001000001002000001002003004005006007000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007

theorem valid : Carrier.Law rule 208 schedule :=
  Lift.checked (k:=207) (rs:=[7, 16, 25, 34, 43, 51, 54, 56, 57, 58, 59, 60, 61, 65, 68, 69, 70, 71, 72, 74, 75, 78, 81, 89, 98]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 7 rule :=
  Lift.compatible (k:=207) (rs:=[7, 16, 25, 34, 43, 51, 54, 56, 57, 58, 59, 60, 61, 65, 68, 69, 70, 71, 72, 74, 75, 78, 81, 89, 98]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 208 schedule 2791 (start 15) gridBound103 := runBound103

theorem grid : Lift.gate 208 14 15 frame split 19230
    (Carrier.stop 208 schedule gridBound103) = true := by decide +kernel

theorem entered : Lift.Entry rule 19230 frame split :=
  Lift.gate_entry valid blank_chain grid

open Balance Reachability

theorem mass : Balance.test ⟨-11,-12,26,32⟩ 104 15 19230
    (Carrier.stop 208 schedule gridBound103) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 19230 ≤ 104 :=
  Balance.measured valid blank_chain mass p

theorem initial : Completion.check (Completion.make rule 104 (by decide) 0 .left) = true :=
  by decide +kernel

theorem every (M : Nat) (h : 104 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 19230 frame ∧
      Highway (fun i => orbit v (19230+i)) (Lift.period 7) (twice frame.unit) :=
  Completion.every (B:=104) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) initial M h

#print axioms bounded
#print axioms every
end Bound103
