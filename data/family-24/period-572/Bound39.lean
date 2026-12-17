import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runBound39 204 0x700800900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f05005105205305405505605705805905a05b05c05d05e05f06006106206306406506606706806906a06b06c06d06e06f070071072073000001002003004005006007000001002003004005006007000001002003004005006007000001000000001002003004000001002003000001002003004000001002003004005006000000001002003004005006000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006 20 "" 16384 1742
#last_grid gridBound39 runBound39

namespace Bound39
def rule := Lift.literal 203 [6, 14, 22, 30, 38, 45, 46, 53, 58, 62, 67, 68, 70, 78, 86, 94]
def split : Second.Split 6 := ⟨1,0,4,2,4,2,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-13,-8),.south⟩
def schedule := 0x700800900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f05005105205305405505605705805905a05b05c05d05e05f06006106206306406506606706806906a06b06c06d06e06f070071072073000001002003004005006007000001002003004005006007000001002003004005006007000001000000001002003004000001002003000001002003004000001002003004005006000000001002003004005006000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006

theorem valid : Carrier.Law rule 204 schedule :=
  Lift.checked (k:=203) (rs:=[6, 14, 22, 30, 38, 45, 46, 53, 58, 62, 67, 68, 70, 78, 86, 94]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 6 rule :=
  Lift.compatible (k:=203) (rs:=[6, 14, 22, 30, 38, 45, 46, 53, 58, 62, 67, 68, 70, 78, 86, 94]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 204 schedule 1742 (start 20) gridBound39 := runBound39

theorem grid : Lift.gate 204 14 20 frame split 13789
    (Carrier.stop 204 schedule gridBound39) = true := by decide +kernel

theorem entered : Lift.Entry rule 13789 frame split :=
  Lift.gate_entry valid blank_chain grid

open Balance Reachability

theorem mass : Balance.test ⟨-16,-10,27,23⟩ 102 20 13789
    (Carrier.stop 204 schedule gridBound39) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 13789 ≤ 102 :=
  Balance.measured valid blank_chain mass p

theorem initial : Completion.check (Completion.make rule 102 (by decide) 0 .left) = true :=
  by decide +kernel

theorem every (M : Nat) (h : 102 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 13789 frame ∧
      Highway (fun i => orbit v (13789+i)) (Lift.period 6) (twice frame.unit) :=
  Completion.every (B:=102) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) initial M h

#print axioms bounded
#print axioms every
end Bound39
