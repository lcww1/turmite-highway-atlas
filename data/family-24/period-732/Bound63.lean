import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runBound63 188 0x900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f05005105205305405505605705805905a05b05c05d05e05f06006106206306406506606706806906a06b06c06d000001000001002000001000001002003004005000000000000001000001002000000001000000001000000000001002003004005006007008000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008 11 "" 16384 1305
#last_grid gridBound63 runBound63

namespace Bound63
def rule := Lift.literal 187 [8, 18, 28, 38, 48, 57, 58, 59, 61, 62, 64, 65, 68, 70, 71, 72, 73, 79, 81, 84, 86]
def split : Second.Split 8 := ⟨4,6,8,1,0,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(0,-17),.south⟩
def schedule := 0x900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f05005105205305405505605705805905a05b05c05d05e05f06006106206306406506606706806906a06b06c06d000001000001002000001000001002003004005000000000000001000001002000000001000000001000000000001002003004005006007008000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008

theorem valid : Carrier.Law rule 188 schedule :=
  Lift.checked (k:=187) (rs:=[8, 18, 28, 38, 48, 57, 58, 59, 61, 62, 64, 65, 68, 70, 71, 72, 73, 79, 81, 84, 86]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 8 rule :=
  Lift.compatible (k:=187) (rs:=[8, 18, 28, 38, 48, 57, 58, 59, 61, 62, 64, 65, 68, 70, 71, 72, 73, 79, 81, 84, 86]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 188 schedule 1305 (start 11) gridBound63 := runBound63

theorem grid : Lift.gate 188 13 11 frame split 11115
    (Carrier.stop 188 schedule gridBound63) = true := by decide +kernel

theorem entered : Lift.Entry rule 11115 frame split :=
  Lift.gate_entry valid blank_chain grid

open Balance Reachability

theorem mass : Balance.test ⟨-7,-18,21,24⟩ 94 11 11115
    (Carrier.stop 188 schedule gridBound63) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 11115 ≤ 94 :=
  Balance.measured valid blank_chain mass p

theorem initial : Completion.check (Completion.make rule 94 (by decide) 0 .left) = true :=
  by decide +kernel

theorem every (M : Nat) (h : 94 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 11115 frame ∧
      Highway (fun i => orbit v (11115+i)) (Lift.period 8) (twice frame.unit) :=
  Completion.every (B:=94) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) initial M h

#print axioms bounded
#print axioms every
end Bound63
