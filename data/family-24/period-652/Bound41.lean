import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runBound41 192 0x800900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f05005105205305405505605705805905a05b05c05d05e05f06006106206306406506606706806906a06b06c06d000001002003004005006007000000000001002003004000000001000001002000000000001002000000001002003000001000001002000000000001002003004005006007000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007 13 "" 16384 1767
#last_grid gridBound41 runBound41

namespace Bound41
def rule := Lift.literal 191 [7, 16, 25, 34, 43, 51, 52, 53, 56, 58, 62, 63, 66, 67, 68, 71, 73, 74, 79, 80, 81, 89]
def split : Second.Split 7 := ⟨4,0,6,0,5,1,rfl,rfl,rfl⟩
def frame : Frame := ⟨(18,-6),.east⟩
def schedule := 0x800900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f05005105205305405505605705805905a05b05c05d05e05f06006106206306406506606706806906a06b06c06d000001002003004005006007000000000001002003004000000001000001002000000000001002000000001002003000001000001002000000000001002003004005006007000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007

theorem valid : Carrier.Law rule 192 schedule :=
  Lift.checked (k:=191) (rs:=[7, 16, 25, 34, 43, 51, 52, 53, 56, 58, 62, 63, 66, 67, 68, 71, 73, 74, 79, 80, 81, 89]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 7 rule :=
  Lift.compatible (k:=191) (rs:=[7, 16, 25, 34, 43, 51, 52, 53, 56, 58, 62, 63, 66, 67, 68, 71, 73, 74, 79, 80, 81, 89]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 192 schedule 1767 (start 13) gridBound41 := runBound41

theorem grid : Lift.gate 192 21 13 frame split 15328
    (Carrier.stop 192 schedule gridBound41) = true := by decide +kernel

theorem entered : Lift.Entry rule 15328 frame split :=
  Lift.gate_entry valid blank_chain grid

open Balance Reachability

theorem mass : Balance.test ⟨-9,-15,29,29⟩ 96 13 15328
    (Carrier.stop 192 schedule gridBound41) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 15328 ≤ 96 :=
  Balance.measured valid blank_chain mass p

theorem initial : Completion.check (Completion.make rule 96 (by decide) 0 .left) = true :=
  by decide +kernel

theorem every (M : Nat) (h : 96 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 15328 frame ∧
      Highway (fun i => orbit v (15328+i)) (Lift.period 7) (twice frame.unit) :=
  Completion.every (B:=96) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) initial M h

#print axioms bounded
#print axioms every
end Bound41
