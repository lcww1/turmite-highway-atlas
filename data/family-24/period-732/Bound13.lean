import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runBound13 206 0x900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f05005105205305405505605705805905a05b05c05d05e05f06006106206306406506606706806906a06b06c06d06e06f07007107207307407500000100200300400500600700800900a00b00c00d00e00f000001000000001002000001002003004005006007000000001000000001002000000000001002003004005006007008000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008 23 "" 16384 3667
#last_grid gridBound13 runBound13

namespace Bound13
def rule := Lift.literal 205 [8, 18, 28, 38, 48, 57, 58, 59, 62, 63, 65, 66, 74, 77, 78, 80, 96]
def split : Second.Split 8 := ⟨5,5,4,0,1,4,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-16,-17),.south⟩
def schedule := 0x900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f05005105205305405505605705805905a05b05c05d05e05f06006106206306406506606706806906a06b06c06d06e06f07007107207307407500000100200300400500600700800900a00b00c00d00e00f000001000000001002000001002003004005006007000000001000000001002000000000001002003004005006007008000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008

theorem valid : Carrier.Law rule 206 schedule :=
  Lift.checked (k:=205) (rs:=[8, 18, 28, 38, 48, 57, 58, 59, 62, 63, 65, 66, 74, 77, 78, 80, 96]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 8 rule :=
  Lift.compatible (k:=205) (rs:=[8, 18, 28, 38, 48, 57, 58, 59, 62, 63, 65, 66, 74, 77, 78, 80, 96]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 206 schedule 3667 (start 23) gridBound13 := runBound13

theorem grid : Lift.gate 206 14 23 frame split 33579
    (Carrier.stop 206 schedule gridBound13) = true := by decide +kernel

theorem entered : Lift.Entry rule 33579 frame split :=
  Lift.gate_entry valid blank_chain grid

open Balance Reachability

theorem mass : Balance.test ⟨-19,-19,41,34⟩ 103 23 33579
    (Carrier.stop 206 schedule gridBound13) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 33579 ≤ 103 :=
  Balance.measured valid blank_chain mass p

theorem initial : Completion.check (Completion.make rule 103 (by decide) 0 .left) = true :=
  by decide +kernel

theorem every (M : Nat) (h : 103 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 33579 frame ∧
      Highway (fun i => orbit v (33579+i)) (Lift.period 8) (twice frame.unit) :=
  Completion.every (B:=103) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) initial M h

#print axioms bounded
#print axioms every
end Bound13
