import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runBound31 190 0x700800900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f05005105205305405505605705805905a05b05c05d05e05f06006106206306406500000100200300400500600700000100200300400500600700000100200300400500600000100200000000100000100000100200300400000100200300400000000100200300400500600700800900a00b00c00d000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006 38 "" 16384 9954
#last_grid gridBound31 runBound31

namespace Bound31
def rule := Lift.literal 189 [6, 14, 22, 30, 38, 52, 53, 58, 63, 65, 67, 68, 71, 78, 86, 94]
def split : Second.Split 6 := ⟨0,4,3,3,0,3,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-31,-6),.south⟩
def schedule := 0x700800900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f05005105205305405505605705805905a05b05c05d05e05f06006106206306406500000100200300400500600700000100200300400500600700000100200300400500600000100200000000100000100000100200300400000100200300400000000100200300400500600700800900a00b00c00d000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006

theorem valid : Carrier.Law rule 190 schedule :=
  Lift.checked (k:=189) (rs:=[6, 14, 22, 30, 38, 52, 53, 58, 63, 65, 67, 68, 71, 78, 86, 94]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 6 rule :=
  Lift.compatible (k:=189) (rs:=[6, 14, 22, 30, 38, 52, 53, 58, 63, 65, 67, 68, 71, 78, 86, 94]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 190 schedule 9954 (start 38) gridBound31 := runBound31

theorem grid : Lift.gate 190 29 38 frame split 84873
    (Carrier.stop 190 schedule gridBound31) = true := by decide +kernel

theorem entered : Lift.Entry rule 84873 frame split :=
  Lift.gate_entry valid blank_chain grid

open Balance Reachability

theorem mass : Balance.test ⟨-34,-23,65,62⟩ 95 38 84873
    (Carrier.stop 190 schedule gridBound31) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 84873 ≤ 95 :=
  Balance.measured valid blank_chain mass p

theorem initial : Completion.check (Completion.make rule 95 (by decide) 0 .left) = true :=
  by decide +kernel

theorem every (M : Nat) (h : 95 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 84873 frame ∧
      Highway (fun i => orbit v (84873+i)) (Lift.period 6) (twice frame.unit) :=
  Completion.every (B:=95) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) initial M h

#print axioms bounded
#print axioms every
end Bound31
