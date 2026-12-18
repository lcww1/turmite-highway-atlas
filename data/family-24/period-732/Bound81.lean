import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runBound81 196 0x900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f05005105205305405505605705805905a05b05c05d05e05f06006106206306406506606706806906a06b000001002003004005006007008009000000000000000000001000000000001002000000000001002003000001002000000001000000001000000000001002003004005006007008000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008 11 "" 16384 1271
#last_grid gridBound81 runBound81

namespace Bound81
def rule := Lift.literal 195 [8, 18, 28, 38, 48, 57, 58, 59, 61, 62, 64, 65, 68, 72, 73, 74, 77, 78, 79, 81, 82, 83, 84, 85, 86, 96]
def split : Second.Split 8 := ⟨4,4,8,1,2,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(0,-17),.south⟩
def schedule := 0x900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f05005105205305405505605705805905a05b05c05d05e05f06006106206306406506606706806906a06b000001002003004005006007008009000000000000000000001000000000001002000000000001002003000001002000000001000000001000000000001002003004005006007008000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008

theorem valid : Carrier.Law rule 196 schedule :=
  Lift.checked (k:=195) (rs:=[8, 18, 28, 38, 48, 57, 58, 59, 61, 62, 64, 65, 68, 72, 73, 74, 77, 78, 79, 81, 82, 83, 84, 85, 86, 96]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 8 rule :=
  Lift.compatible (k:=195) (rs:=[8, 18, 28, 38, 48, 57, 58, 59, 61, 62, 64, 65, 68, 72, 73, 74, 77, 78, 79, 81, 82, 83, 84, 85, 86, 96]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 196 schedule 1271 (start 11) gridBound81 := runBound81

theorem grid : Lift.gate 196 13 11 frame split 11079
    (Carrier.stop 196 schedule gridBound81) = true := by decide +kernel

theorem entered : Lift.Entry rule 11079 frame split :=
  Lift.gate_entry valid blank_chain grid

open Balance Reachability

theorem mass : Balance.test ⟨-7,-18,23,24⟩ 98 11 11079
    (Carrier.stop 196 schedule gridBound81) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 11079 ≤ 98 :=
  Balance.measured valid blank_chain mass p

theorem initial : Completion.check (Completion.make rule 98 (by decide) 0 .left) = true :=
  by decide +kernel

theorem every (M : Nat) (h : 98 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 11079 frame ∧
      Highway (fun i => orbit v (11079+i)) (Lift.period 8) (twice frame.unit) :=
  Completion.every (B:=98) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) initial M h

#print axioms bounded
#print axioms every
end Bound81
