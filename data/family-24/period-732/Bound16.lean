import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runBound16 198 0x900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f05005105205305405505605705805905a05b05c05d05e05f06006106206306406506606706806906a06b06c06d00000100200300400500600700800900a000001000000000000000001000001000000001000000000000001000000001002000000001002003000000001002003004005006007008000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008 18 "" 16384 2793
#last_grid gridBound16 runBound16

namespace Bound16
def rule := Lift.literal 197 [8, 18, 28, 38, 48, 57, 58, 62, 63, 66, 67, 69, 70, 71, 72, 74, 75, 77, 79, 80, 81, 82, 83, 85, 96]
def split : Second.Split 8 := ⟨0,1,7,5,5,1,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-13,19),.west⟩
def schedule := 0x900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f05005105205305405505605705805905a05b05c05d05e05f06006106206306406506606706806906a06b06c06d00000100200300400500600700800900a000001000000000000000001000001000000001000000000000001000000001002000000001002003000000001002003004005006007008000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008

theorem valid : Carrier.Law rule 198 schedule :=
  Lift.checked (k:=197) (rs:=[8, 18, 28, 38, 48, 57, 58, 62, 63, 66, 67, 69, 70, 71, 72, 74, 75, 77, 79, 80, 81, 82, 83, 85, 96]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 8 rule :=
  Lift.compatible (k:=197) (rs:=[8, 18, 28, 38, 48, 57, 58, 62, 63, 66, 67, 69, 70, 71, 72, 74, 75, 77, 79, 80, 81, 82, 83, 85, 96]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 198 schedule 2793 (start 18) gridBound16 := runBound16

theorem grid : Lift.gate 198 15 18 frame split 22290
    (Carrier.stop 198 schedule gridBound16) = true := by decide +kernel

theorem entered : Lift.Entry rule 22290 frame split :=
  Lift.gate_entry valid blank_chain grid

open Balance Reachability

theorem mass : Balance.test ⟨-14,-11,28,34⟩ 99 18 22290
    (Carrier.stop 198 schedule gridBound16) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 22290 ≤ 99 :=
  Balance.measured valid blank_chain mass p

theorem initial : Completion.check (Completion.make rule 99 (by decide) 0 .left) = true :=
  by decide +kernel

theorem every (M : Nat) (h : 99 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 22290 frame ∧
      Highway (fun i => orbit v (22290+i)) (Lift.period 8) (twice frame.unit) :=
  Completion.every (B:=99) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) initial M h

#print axioms bounded
#print axioms every
end Bound16
