import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runBound66 214 0x800900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f05005105205305405505605705805905a05b05c05d05e05f06006106206306406506606706806906a06b06c06d06e06f07007107207307407507607707807907a00000100200300400500600700800000100200300400500600700800900a000000000001002000000000001000000000001002003000001002000001000001002003000000001000001002003004005006007000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007 16 "" 16384 2523
#last_grid gridBound66 runBound66

namespace Bound66
def rule := Lift.literal 213 [7, 16, 25, 34, 43, 51, 53, 54, 58, 60, 63, 67, 68, 69, 71, 72, 73, 76, 77, 78, 89, 98]
def split : Second.Split 7 := ⟨1,2,2,3,3,5,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-6,-11),.south⟩
def schedule := 0x800900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f05005105205305405505605705805905a05b05c05d05e05f06006106206306406506606706806906a06b06c06d06e06f07007107207307407507607707807907a00000100200300400500600700800000100200300400500600700800900a000000000001002000000000001000000000001002003000001002000001000001002003000000001000001002003004005006007000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007

theorem valid : Carrier.Law rule 214 schedule :=
  Lift.checked (k:=213) (rs:=[7, 16, 25, 34, 43, 51, 53, 54, 58, 60, 63, 67, 68, 69, 71, 72, 73, 76, 77, 78, 89, 98]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 7 rule :=
  Lift.compatible (k:=213) (rs:=[7, 16, 25, 34, 43, 51, 53, 54, 58, 60, 63, 67, 68, 69, 71, 72, 73, 76, 77, 78, 89, 98]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 214 schedule 2523 (start 16) gridBound66 := runBound66

theorem grid : Lift.gate 214 13 16 frame split 18443
    (Carrier.stop 214 schedule gridBound66) = true := by decide +kernel

theorem entered : Lift.Entry rule 18443 frame split :=
  Lift.gate_entry valid blank_chain grid

open Balance Reachability

theorem mass : Balance.test ⟨-12,-12,26,30⟩ 107 16 18443
    (Carrier.stop 214 schedule gridBound66) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 18443 ≤ 107 :=
  Balance.measured valid blank_chain mass p

theorem initial : Completion.check (Completion.make rule 107 (by decide) 0 .left) = true :=
  by decide +kernel

theorem every (M : Nat) (h : 107 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 18443 frame ∧
      Highway (fun i => orbit v (18443+i)) (Lift.period 7) (twice frame.unit) :=
  Completion.every (B:=107) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) initial M h

#print axioms bounded
#print axioms every
end Bound66
