import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runBound04 204 0x500600700800900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f05005105205305405505605705805905a05b05c05d05e05f06006106206306406506606706806906a06b06c06d06e000000000000001000000000000001002003000001002003004000001002003004005000001002003004005000001002003004005000001002003004005000001002003004000001002003004005000000000000001000000000000001002003000001002003004000001002003004005000001002003004005000001002003004005000001002003004005000001002003004 27 "" 16384 6734
#last_grid gridBound04 runBound04

namespace Bound04
def rule := Lift.literal 203 [4, 10, 16, 22, 28, 33, 37, 38, 39, 40, 42, 43, 44, 45, 51, 56, 62, 68, 74, 80, 85, 89, 90, 91, 92, 94, 95, 96, 97]
def split : Second.Split 4 := ⟨0,0,4,1,2,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-17,-14),.south⟩
def schedule := 0x500600700800900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f05005105205305405505605705805905a05b05c05d05e05f06006106206306406506606706806906a06b06c06d06e000000000000001000000000000001002003000001002003004000001002003004005000001002003004005000001002003004005000001002003004005000001002003004000001002003004005000000000000001000000000000001002003000001002003004000001002003004005000001002003004005000001002003004005000001002003004005000001002003004

theorem valid : Carrier.Law rule 204 schedule :=
  Lift.checked (k:=203) (rs:=[4, 10, 16, 22, 28, 33, 37, 38, 39, 40, 42, 43, 44, 45, 51, 56, 62, 68, 74, 80, 85, 89, 90, 91, 92, 94, 95, 96, 97]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 4 rule :=
  Lift.compatible (k:=203) (rs:=[4, 10, 16, 22, 28, 33, 37, 38, 39, 40, 42, 43, 44, 45, 51, 56, 62, 68, 74, 80, 85, 89, 90, 91, 92, 94, 95, 96, 97]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 204 schedule 6734 (start 27) gridBound04 := runBound04

theorem grid : Lift.gate 204 18 27 frame split 34649
    (Carrier.stop 204 schedule gridBound04) = true := by decide +kernel

theorem entered : Lift.Entry rule 34649 frame split :=
  Lift.gate_entry valid blank_chain grid

open Balance Reachability

theorem mass : Balance.test ⟨-23,-20,44,48⟩ 102 27 34649
    (Carrier.stop 204 schedule gridBound04) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 34649 ≤ 102 :=
  Balance.measured valid blank_chain mass p

theorem initial : Completion.check (Completion.make rule 102 (by decide) 0 .left) = true :=
  by decide +kernel

theorem every (M : Nat) (h : 102 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 34649 frame ∧
      Highway (fun i => orbit v (34649+i)) (Lift.period 4) (twice frame.unit) :=
  Completion.every (B:=102) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) initial M h

#print axioms bounded
#print axioms every
end Bound04
