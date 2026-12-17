import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runBound96 192 0x800900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f05005105205305405505605705805905a05b05c05d05e05f06006106206306406506606706806906a06b06c06d00000100200300400500600700800900a00b00c000001002000000000001002000000001002000001002000000000000001002003004000000000001002003004005006007000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007 13 "" 16384 1833
#last_grid gridBound96 runBound96

namespace Bound96
def rule := Lift.literal 191 [7, 16, 25, 34, 43, 51, 52, 53, 58, 59, 60, 61, 64, 67, 68, 71, 72, 73, 76, 89]
def split : Second.Split 7 := ⟨2,5,7,2,0,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(18,-6),.east⟩
def schedule := 0x800900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f05005105205305405505605705805905a05b05c05d05e05f06006106206306406506606706806906a06b06c06d00000100200300400500600700800900a00b00c000001002000000000001002000000001002000001002000000000000001002003004000000000001002003004005006007000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007

theorem valid : Carrier.Law rule 192 schedule :=
  Lift.checked (k:=191) (rs:=[7, 16, 25, 34, 43, 51, 52, 53, 58, 59, 60, 61, 64, 67, 68, 71, 72, 73, 76, 89]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 7 rule :=
  Lift.compatible (k:=191) (rs:=[7, 16, 25, 34, 43, 51, 52, 53, 58, 59, 60, 61, 64, 67, 68, 71, 72, 73, 76, 89]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 192 schedule 1833 (start 13) gridBound96 := runBound96

theorem grid : Lift.gate 192 21 13 frame split 15944
    (Carrier.stop 192 schedule gridBound96) = true := by decide +kernel

theorem entered : Lift.Entry rule 15944 frame split :=
  Lift.gate_entry valid blank_chain grid

open Balance Reachability

theorem mass : Balance.test ⟨-9,-15,29,31⟩ 96 13 15944
    (Carrier.stop 192 schedule gridBound96) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 15944 ≤ 96 :=
  Balance.measured valid blank_chain mass p

theorem initial : Completion.check (Completion.make rule 96 (by decide) 0 .left) = true :=
  by decide +kernel

theorem every (M : Nat) (h : 96 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 15944 frame ∧
      Highway (fun i => orbit v (15944+i)) (Lift.period 7) (twice frame.unit) :=
  Completion.every (B:=96) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) initial M h

#print axioms bounded
#print axioms every
end Bound96
