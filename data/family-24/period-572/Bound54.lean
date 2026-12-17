import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runBound54 196 0x700800900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f05005105205305405505605705805905a05b05c05d05e05f06006106206306406506606706806906a06b000001002003004005006007000001002003004005006007000001002003004005006007000000001002003004000000001000001000000001002000001002000001002003004005000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006 22 "" 16384 1835
#last_grid gridBound54 runBound54

namespace Bound54
def rule := Lift.literal 195 [6, 14, 22, 30, 38, 46, 52, 55, 58, 59, 61, 63, 64, 69, 70, 78, 86, 94]
def split : Second.Split 6 := ⟨2,2,1,1,2,5,rfl,rfl,rfl⟩
def frame : Frame := ⟨(10,-12),.east⟩
def schedule := 0x700800900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f05005105205305405505605705805905a05b05c05d05e05f06006106206306406506606706806906a06b000001002003004005006007000001002003004005006007000001002003004005006007000000001002003004000000001000001000000001002000001002000001002003004005000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006

theorem valid : Carrier.Law rule 196 schedule :=
  Lift.checked (k:=195) (rs:=[6, 14, 22, 30, 38, 46, 52, 55, 58, 59, 61, 63, 64, 69, 70, 78, 86, 94]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 6 rule :=
  Lift.compatible (k:=195) (rs:=[6, 14, 22, 30, 38, 46, 52, 55, 58, 59, 61, 63, 64, 69, 70, 78, 86, 94]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 196 schedule 1835 (start 22) gridBound54 := runBound54

theorem grid : Lift.gate 196 15 22 frame split 14920
    (Carrier.stop 196 schedule gridBound54) = true := by decide +kernel

theorem entered : Lift.Entry rule 14920 frame split :=
  Lift.gate_entry valid blank_chain grid

open Balance Reachability

theorem mass : Balance.test ⟨-18,-15,30,31⟩ 98 22 14920
    (Carrier.stop 196 schedule gridBound54) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 14920 ≤ 98 :=
  Balance.measured valid blank_chain mass p

theorem initial : Completion.check (Completion.make rule 98 (by decide) 0 .left) = true :=
  by decide +kernel

theorem every (M : Nat) (h : 98 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 14920 frame ∧
      Highway (fun i => orbit v (14920+i)) (Lift.period 6) (twice frame.unit) :=
  Completion.every (B:=98) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) initial M h

#print axioms bounded
#print axioms every
end Bound54
