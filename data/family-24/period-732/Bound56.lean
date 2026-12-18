import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runBound56 188 0x900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f05005105205305405505605705805905a05b05c05d05e05f06006106206306406506606706806906a06b06c000000001002003004005000000001002000001002000001002000000000001002003000001000001002000001000001002003004005006007008000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008 18 "" 16384 1835
#last_grid gridBound56 runBound56

namespace Bound56
def rule := Lift.literal 187 [8, 18, 28, 38, 48, 57, 59, 62, 64, 68, 69, 70, 73, 76, 79, 80, 86, 87]
def split : Second.Split 8 := ⟨0,6,2,5,0,6,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-6,-11),.south⟩
def schedule := 0x900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f05005105205305405505605705805905a05b05c05d05e05f06006106206306406506606706806906a06b06c000000001002003004005000000001002000001002000001002000000000001002003000001000001002000001000001002003004005006007008000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008

theorem valid : Carrier.Law rule 188 schedule :=
  Lift.checked (k:=187) (rs:=[8, 18, 28, 38, 48, 57, 59, 62, 64, 68, 69, 70, 73, 76, 79, 80, 86, 87]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 8 rule :=
  Lift.compatible (k:=187) (rs:=[8, 18, 28, 38, 48, 57, 59, 62, 64, 68, 69, 70, 73, 76, 79, 80, 86, 87]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 188 schedule 1835 (start 18) gridBound56 := runBound56

theorem grid : Lift.gate 188 13 18 frame split 16927
    (Carrier.stop 188 schedule gridBound56) = true := by decide +kernel

theorem entered : Lift.Entry rule 16927 frame split :=
  Lift.gate_entry valid blank_chain grid

open Balance Reachability

theorem mass : Balance.test ⟨-14,-12,27,27⟩ 94 18 16927
    (Carrier.stop 188 schedule gridBound56) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 16927 ≤ 94 :=
  Balance.measured valid blank_chain mass p

theorem initial : Completion.check (Completion.make rule 94 (by decide) 0 .left) = true :=
  by decide +kernel

theorem every (M : Nat) (h : 94 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 16927 frame ∧
      Highway (fun i => orbit v (16927+i)) (Lift.period 8) (twice frame.unit) :=
  Completion.every (B:=94) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) initial M h

#print axioms bounded
#print axioms every
end Bound56
