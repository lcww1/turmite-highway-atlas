import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runBound121 214 0x900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f05005105205305405505605705805905a05b05c05d05e05f06006106206306406506606706806906a06b06c06d06e06f070071072073000000001000000000001000000001002000000000000001002003004005000001000001000001000000000001002003004000001000000000000001002003004005006000001000000000001002003004005006007008000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008 20 "" 16384 2456
#last_grid gridBound121 runBound121

namespace Bound121
def rule := Lift.literal 213 [8, 18, 28, 38, 48, 57, 58, 59, 61, 68, 69, 70, 71, 73, 78, 79, 80, 82, 84, 86, 92, 93, 94, 95, 98, 99, 101, 102, 103, 105, 106]
def split : Second.Split 8 := ⟨1,6,4,4,0,4,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-5,-16),.south⟩
def schedule := 0x900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f05005105205305405505605705805905a05b05c05d05e05f06006106206306406506606706806906a06b06c06d06e06f070071072073000000001000000000001000000001002000000000000001002003004005000001000001000001000000000001002003004000001000000000000001002003004005006000001000000000001002003004005006007008000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008

theorem valid : Carrier.Law rule 214 schedule :=
  Lift.checked (k:=213) (rs:=[8, 18, 28, 38, 48, 57, 58, 59, 61, 68, 69, 70, 71, 73, 78, 79, 80, 82, 84, 86, 92, 93, 94, 95, 98, 99, 101, 102, 103, 105, 106]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 8 rule :=
  Lift.compatible (k:=213) (rs:=[8, 18, 28, 38, 48, 57, 58, 59, 61, 68, 69, 70, 71, 73, 78, 79, 80, 82, 84, 86, 92, 93, 94, 95, 98, 99, 101, 102, 103, 105, 106]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 214 schedule 2456 (start 20) gridBound121 := runBound121

theorem grid : Lift.gate 214 13 20 frame split 19565
    (Carrier.stop 214 schedule gridBound121) = true := by decide +kernel

theorem entered : Lift.Entry rule 19565 frame split :=
  Lift.gate_entry valid blank_chain grid

open Balance Reachability

theorem mass : Balance.test ⟨-16,-17,30,29⟩ 107 20 19565
    (Carrier.stop 214 schedule gridBound121) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 19565 ≤ 107 :=
  Balance.measured valid blank_chain mass p

theorem initial : Completion.check (Completion.make rule 107 (by decide) 0 .left) = true :=
  by decide +kernel

theorem every (M : Nat) (h : 107 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 19565 frame ∧
      Highway (fun i => orbit v (19565+i)) (Lift.period 8) (twice frame.unit) :=
  Completion.every (B:=107) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) initial M h

#print axioms bounded
#print axioms every
end Bound121
