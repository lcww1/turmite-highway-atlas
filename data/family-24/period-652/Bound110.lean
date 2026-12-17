import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runBound110 216 0x800900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f05005105205305405505605705805905a05b05c05d05e05f06006106206306406506606706806906a06b06c06d06e06f07007107207300000100200300400500600700800000100200300400500600700800000100200300400500600700800900a000001000001002003004000000001000000000001000000000000000000000001002003004000000000001002003004005006007000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007 12 "" 16384 2529
#last_grid gridBound110 runBound110

namespace Bound110
def rule := Lift.literal 215 [7, 16, 25, 34, 43, 51, 52, 53, 58, 59, 60, 61, 62, 63, 64, 66, 67, 68, 70, 71, 76, 78, 89, 98, 107]
def split : Second.Split 7 := ⟨2,1,6,2,4,1,rfl,rfl,rfl⟩
def frame : Frame := ⟨(18,-6),.east⟩
def schedule := 0x800900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f05005105205305405505605705805905a05b05c05d05e05f06006106206306406506606706806906a06b06c06d06e06f07007107207300000100200300400500600700800000100200300400500600700800000100200300400500600700800900a000001000001002003004000000001000000000001000000000000000000000001002003004000000000001002003004005006007000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007

theorem valid : Carrier.Law rule 216 schedule :=
  Lift.checked (k:=215) (rs:=[7, 16, 25, 34, 43, 51, 52, 53, 58, 59, 60, 61, 62, 63, 64, 66, 67, 68, 70, 71, 76, 78, 89, 98, 107]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 7 rule :=
  Lift.compatible (k:=215) (rs:=[7, 16, 25, 34, 43, 51, 52, 53, 58, 59, 60, 61, 62, 63, 64, 66, 67, 68, 70, 71, 76, 78, 89, 98, 107]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 216 schedule 2529 (start 12) gridBound110 := runBound110

theorem grid : Lift.gate 216 23 12 frame split 19540
    (Carrier.stop 216 schedule gridBound110) = true := by decide +kernel

theorem entered : Lift.Entry rule 19540 frame split :=
  Lift.gate_entry valid blank_chain grid

open Balance Reachability

theorem mass : Balance.test ⟨-8,-17,28,36⟩ 108 12 19540
    (Carrier.stop 216 schedule gridBound110) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 19540 ≤ 108 :=
  Balance.measured valid blank_chain mass p

theorem initial : Completion.check (Completion.make rule 108 (by decide) 0 .left) = true :=
  by decide +kernel

theorem every (M : Nat) (h : 108 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 19540 frame ∧
      Highway (fun i => orbit v (19540+i)) (Lift.period 7) (twice frame.unit) :=
  Completion.every (B:=108) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) initial M h

#print axioms bounded
#print axioms every
end Bound110
