import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runBound45 220 0x700800900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f05005105205305405505605705805905a05b05c05d05e05f06006106206306406506606706806906a06b06c06d06e06f07007107207307407507607707807907a000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007008000001002003004000001000001002000000001000000001002003004005000001002003000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006 15 "" 16384 2491
#last_grid gridBound45 runBound45

namespace Bound45
def rule := Lift.literal 219 [6, 14, 22, 30, 38, 46, 50, 56, 57, 59, 60, 63, 65, 70, 79, 87, 95, 103]
def split : Second.Split 6 := ⟨1,1,3,2,3,3,rfl,rfl,rfl⟩
def frame : Frame := ⟨(15,4),.north⟩
def schedule := 0x700800900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f05005105205305405505605705805905a05b05c05d05e05f06006106206306406506606706806906a06b06c06d06e06f07007107207307407507607707807907a000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007008000001002003004000001000001002000000001000000001002003004005000001002003000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006

theorem valid : Carrier.Law rule 220 schedule :=
  Lift.checked (k:=219) (rs:=[6, 14, 22, 30, 38, 46, 50, 56, 57, 59, 60, 63, 65, 70, 79, 87, 95, 103]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 6 rule :=
  Lift.compatible (k:=219) (rs:=[6, 14, 22, 30, 38, 46, 50, 56, 57, 59, 60, 63, 65, 70, 79, 87, 95, 103]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 220 schedule 2491 (start 15) gridBound45 := runBound45

theorem grid : Lift.gate 220 19 15 frame split 19237
    (Carrier.stop 220 schedule gridBound45) = true := by decide +kernel

theorem entered : Lift.Entry rule 19237 frame split :=
  Lift.gate_entry valid blank_chain grid

open Balance Reachability

theorem mass : Balance.test ⟨-11,-21,30,33⟩ 110 15 19237
    (Carrier.stop 220 schedule gridBound45) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 19237 ≤ 110 :=
  Balance.measured valid blank_chain mass p

theorem initial : Completion.check (Completion.make rule 110 (by decide) 0 .left) = true :=
  by decide +kernel

theorem every (M : Nat) (h : 110 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 19237 frame ∧
      Highway (fun i => orbit v (19237+i)) (Lift.period 6) (twice frame.unit) :=
  Completion.every (B:=110) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) initial M h

#print axioms bounded
#print axioms every
end Bound45
