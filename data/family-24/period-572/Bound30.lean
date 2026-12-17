import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runBound30 220 0x700800900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f05005105205305405505605705805905a05b05c05d05e05f06006106206306406506606706806906a06b06c06d06e06f07007107207307407507607707807907a07b000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006000000001002003004000001000001002003000000001002000000000000000001000000001000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006 28 "" 16384 9584
#last_grid gridBound30 runBound30

namespace Bound30
def rule := Lift.literal 219 [6, 14, 22, 30, 38, 46, 48, 49, 51, 52, 53, 54, 55, 58, 59, 63, 65, 70, 71, 78, 86, 94, 102]
def split : Second.Split 6 := ⟨0,4,2,3,0,4,rfl,rfl,rfl⟩
def frame : Frame := ⟨(12,11),.north⟩
def schedule := 0x700800900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f05005105205305405505605705805905a05b05c05d05e05f06006106206306406506606706806906a06b06c06d06e06f07007107207307407507607707807907a07b000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006000000001002003004000001000001002003000000001002000000000000000001000000001000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006

theorem valid : Carrier.Law rule 220 schedule :=
  Lift.checked (k:=219) (rs:=[6, 14, 22, 30, 38, 46, 48, 49, 51, 52, 53, 54, 55, 58, 59, 63, 65, 70, 71, 78, 86, 94, 102]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 6 rule :=
  Lift.compatible (k:=219) (rs:=[6, 14, 22, 30, 38, 46, 48, 49, 51, 52, 53, 54, 55, 58, 59, 63, 65, 70, 71, 78, 86, 94, 102]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 220 schedule 9584 (start 28) gridBound30 := runBound30

theorem grid : Lift.gate 220 22 28 frame split 58403
    (Carrier.stop 220 schedule gridBound30) = true := by decide +kernel

theorem entered : Lift.Entry rule 58403 frame split :=
  Lift.gate_entry valid blank_chain grid

open Balance Reachability

theorem mass : Balance.test ⟨-24,-36,47,58⟩ 110 28 58403
    (Carrier.stop 220 schedule gridBound30) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 58403 ≤ 110 :=
  Balance.measured valid blank_chain mass p

theorem initial : Completion.check (Completion.make rule 110 (by decide) 0 .left) = true :=
  by decide +kernel

theorem every (M : Nat) (h : 110 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 58403 frame ∧
      Highway (fun i => orbit v (58403+i)) (Lift.period 6) (twice frame.unit) :=
  Completion.every (B:=110) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) initial M h

#print axioms bounded
#print axioms every
end Bound30
