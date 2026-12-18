import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runBound131 214 0x900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f05005105205305405505605705805905a05b05c05d05e05f06006106206306406506606706806906a06b06c06d06e06f070071072073000001002003004005006007008009000001002003004005006007008009000001002000000001002000000001000000000001000000000000000000001000000000001000000000000000001002003004005006007008000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008 11 "" 16384 3932
#last_grid gridBound131 runBound131

namespace Bound131
def rule := Lift.literal 213 [8, 18, 28, 38, 48, 57, 58, 59, 60, 61, 63, 64, 65, 67, 68, 69, 70, 71, 72, 74, 75, 76, 78, 79, 82, 83, 86, 96, 106]
def split : Second.Split 8 := ⟨3,6,3,2,0,5,rfl,rfl,rfl⟩
def frame : Frame := ⟨(30,-1),.north⟩
def schedule := 0x900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f05005105205305405505605705805905a05b05c05d05e05f06006106206306406506606706806906a06b06c06d06e06f070071072073000001002003004005006007008009000001002003004005006007008009000001002000000001002000000001000000000001000000000000000000001000000000001000000000000000001002003004005006007008000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008

theorem valid : Carrier.Law rule 214 schedule :=
  Lift.checked (k:=213) (rs:=[8, 18, 28, 38, 48, 57, 58, 59, 60, 61, 63, 64, 65, 67, 68, 69, 70, 71, 72, 74, 75, 76, 78, 79, 82, 83, 86, 96, 106]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 8 rule :=
  Lift.compatible (k:=213) (rs:=[8, 18, 28, 38, 48, 57, 58, 59, 60, 61, 63, 64, 65, 67, 68, 69, 70, 71, 72, 74, 75, 76, 78, 79, 82, 83, 86, 96, 106]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 214 schedule 3932 (start 11) gridBound131 := runBound131

theorem grid : Lift.gate 214 21 11 frame split 27683
    (Carrier.stop 214 schedule gridBound131) = true := by decide +kernel

theorem entered : Lift.Entry rule 27683 frame split :=
  Lift.gate_entry valid blank_chain grid

open Balance Reachability

theorem mass : Balance.test ⟨-7,-22,41,31⟩ 107 11 27683
    (Carrier.stop 214 schedule gridBound131) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 27683 ≤ 107 :=
  Balance.measured valid blank_chain mass p

theorem initial : Completion.check (Completion.make rule 107 (by decide) 0 .left) = true :=
  by decide +kernel

theorem every (M : Nat) (h : 107 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 27683 frame ∧
      Highway (fun i => orbit v (27683+i)) (Lift.period 8) (twice frame.unit) :=
  Completion.every (B:=107) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) initial M h

#print axioms bounded
#print axioms every
end Bound131
