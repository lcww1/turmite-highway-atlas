import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runBound35 216 0x800900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f05005105205305405505605705805905a05b05c05d05e05f06006106206306406506606706806906a06b06c06d06e06f070071072073000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004000001002000001002003004005006000000000000001000001002003000000001000001000001002003004005006007000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007 23 "" 16384 6002
#last_grid gridBound35 runBound35

namespace Bound35
def rule := Lift.literal 215 [7, 16, 25, 34, 43, 51, 53, 55, 56, 60, 62, 63, 64, 65, 72, 75, 80, 89, 98, 107]
def split : Second.Split 7 := ⟨0,4,3,4,1,4,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-4,29),.north⟩
def schedule := 0x800900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f05005105205305405505605705805905a05b05c05d05e05f06006106206306406506606706806906a06b06c06d06e06f070071072073000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004000001002000001002003004005006000000000000001000001002003000000001000001000001002003004005006007000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007

theorem valid : Carrier.Law rule 216 schedule :=
  Lift.checked (k:=215) (rs:=[7, 16, 25, 34, 43, 51, 53, 55, 56, 60, 62, 63, 64, 65, 72, 75, 80, 89, 98, 107]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 7 rule :=
  Lift.compatible (k:=215) (rs:=[7, 16, 25, 34, 43, 51, 53, 55, 56, 60, 62, 63, 64, 65, 72, 75, 80, 89, 98, 107]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 216 schedule 6002 (start 23) gridBound35 := runBound35

theorem grid : Lift.gate 216 13 23 frame split 43079
    (Carrier.stop 216 schedule gridBound35) = true := by decide +kernel

theorem entered : Lift.Entry rule 43079 frame split :=
  Lift.gate_entry valid blank_chain grid

open Balance Reachability

theorem mass : Balance.test ⟨-19,-13,42,44⟩ 108 23 43079
    (Carrier.stop 216 schedule gridBound35) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 43079 ≤ 108 :=
  Balance.measured valid blank_chain mass p

theorem initial : Completion.check (Completion.make rule 108 (by decide) 0 .left) = true :=
  by decide +kernel

theorem every (M : Nat) (h : 108 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 43079 frame ∧
      Highway (fun i => orbit v (43079+i)) (Lift.period 7) (twice frame.unit) :=
  Completion.every (B:=108) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) initial M h

#print axioms bounded
#print axioms every
end Bound35
