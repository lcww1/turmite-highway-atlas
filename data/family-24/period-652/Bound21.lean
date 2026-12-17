import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runBound21 214 0x800900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f05005105205305405505605705805905a05b05c05d05e05f06006106206306406506606706806906a06b06c06d06e06f07007107207307407507607707807907a000001002003004005006007008000001002003004005006007008000000000000001002003004000001002003004000001002000001000000001000001002000001000000000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007 20 "" 16384 2607
#last_grid gridBound21 runBound21

namespace Bound21
def rule := Lift.literal 213 [7, 16, 25, 34, 43, 52, 53, 54, 56, 59, 61, 62, 64, 67, 72, 77, 78, 79, 80, 89, 98]
def split : Second.Split 7 := ⟨0,2,5,4,3,2,rfl,rfl,rfl⟩
def frame : Frame := ⟨(13,18),.north⟩
def schedule := 0x800900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f05005105205305405505605705805905a05b05c05d05e05f06006106206306406506606706806906a06b06c06d06e06f07007107207307407507607707807907a000001002003004005006007008000001002003004005006007008000000000000001002003004000001002003004000001002000001000000001000001002000001000000000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007

theorem valid : Carrier.Law rule 214 schedule :=
  Lift.checked (k:=213) (rs:=[7, 16, 25, 34, 43, 52, 53, 54, 56, 59, 61, 62, 64, 67, 72, 77, 78, 79, 80, 89, 98]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 7 rule :=
  Lift.compatible (k:=213) (rs:=[7, 16, 25, 34, 43, 52, 53, 54, 56, 59, 61, 62, 64, 67, 72, 77, 78, 79, 80, 89, 98]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 214 schedule 2607 (start 20) gridBound21 := runBound21

theorem grid : Lift.gate 214 13 20 frame split 20969
    (Carrier.stop 214 schedule gridBound21) = true := by decide +kernel

theorem entered : Lift.Entry rule 20969 frame split :=
  Lift.gate_entry valid blank_chain grid

open Balance Reachability

theorem mass : Balance.test ⟨-16,-10,35,30⟩ 107 20 20969
    (Carrier.stop 214 schedule gridBound21) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 20969 ≤ 107 :=
  Balance.measured valid blank_chain mass p

theorem initial : Completion.check (Completion.make rule 107 (by decide) 0 .left) = true :=
  by decide +kernel

theorem every (M : Nat) (h : 107 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 20969 frame ∧
      Highway (fun i => orbit v (20969+i)) (Lift.period 7) (twice frame.unit) :=
  Completion.every (B:=107) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) initial M h

#print axioms bounded
#print axioms every
end Bound21
