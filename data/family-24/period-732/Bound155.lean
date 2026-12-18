import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runBound155 206 0x900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f05005105205305405505605705805905a05b05c05d05e05f06006106206306406506606706806906a06b06c06d06e06f07007107207307407500000100200300400500600700800900a000000000001002000000000000000001002000000001000001000001002003000001000000000001002000001002003004005006007008000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008 15 "" 16384 2571
#last_grid gridBound155 runBound155

namespace Bound155
def rule := Lift.literal 205 [8, 18, 28, 38, 48, 57, 60, 61, 62, 64, 68, 70, 72, 73, 76, 77, 78, 79, 80, 83, 84, 85, 96]
def split : Second.Split 8 := ⟨2,3,2,3,3,6,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-6,-11),.south⟩
def schedule := 0x900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f05005105205305405505605705805905a05b05c05d05e05f06006106206306406506606706806906a06b06c06d06e06f07007107207307407500000100200300400500600700800900a000000000001002000000000000000001002000000001000001000001002003000001000000000001002000001002003004005006007008000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008

theorem valid : Carrier.Law rule 206 schedule :=
  Lift.checked (k:=205) (rs:=[8, 18, 28, 38, 48, 57, 60, 61, 62, 64, 68, 70, 72, 73, 76, 77, 78, 79, 80, 83, 84, 85, 96]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 8 rule :=
  Lift.compatible (k:=205) (rs:=[8, 18, 28, 38, 48, 57, 60, 61, 62, 64, 68, 70, 72, 73, 76, 77, 78, 79, 80, 83, 84, 85, 96]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 206 schedule 2571 (start 15) gridBound155 := runBound155

theorem grid : Lift.gate 206 13 15 frame split 21307
    (Carrier.stop 206 schedule gridBound155) = true := by decide +kernel

theorem entered : Lift.Entry rule 21307 frame split :=
  Lift.gate_entry valid blank_chain grid

open Balance Reachability

theorem mass : Balance.test ⟨-11,-12,28,29⟩ 103 15 21307
    (Carrier.stop 206 schedule gridBound155) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 21307 ≤ 103 :=
  Balance.measured valid blank_chain mass p

theorem initial : Completion.check (Completion.make rule 103 (by decide) 0 .left) = true :=
  by decide +kernel

theorem every (M : Nat) (h : 103 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 21307 frame ∧
      Highway (fun i => orbit v (21307+i)) (Lift.period 8) (twice frame.unit) :=
  Completion.every (B:=103) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) initial M h

#print axioms bounded
#print axioms every
end Bound155
