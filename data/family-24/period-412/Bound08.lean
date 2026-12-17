import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runBound08 202 0x500600700800900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f05005105205305405505605705805905a05b05c05d05e05f06006106206306406506606706806906a00000100000100200000100200300400500600700800900a00000100200300400500000100200300400500000100200300400500000100200300400500000100200300400500600700800900000000100200300000100000100200000100200300400500600700800900a000001002003004005000001002003004005000001002003004005000001002003004005000001002003004 29 "" 16384 7704
#last_grid gridBound08 runBound08

namespace Bound08
def rule := Lift.literal 201 [4, 10, 16, 22, 28, 39, 42, 44, 48, 49, 59, 65, 71, 77, 83, 94, 97, 99]
def split : Second.Split 4 := ⟨0,1,3,1,1,1,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-15,-22),.south⟩
def schedule := 0x500600700800900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f05005105205305405505605705805905a05b05c05d05e05f06006106206306406506606706806906a00000100000100200000100200300400500600700800900a00000100200300400500000100200300400500000100200300400500000100200300400500000100200300400500600700800900000000100200300000100000100200000100200300400500600700800900a000001002003004005000001002003004005000001002003004005000001002003004005000001002003004

theorem valid : Carrier.Law rule 202 schedule :=
  Lift.checked (k:=201) (rs:=[4, 10, 16, 22, 28, 39, 42, 44, 48, 49, 59, 65, 71, 77, 83, 94, 97, 99]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 4 rule :=
  Lift.compatible (k:=201) (rs:=[4, 10, 16, 22, 28, 39, 42, 44, 48, 49, 59, 65, 71, 77, 83, 94, 97, 99]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 202 schedule 7704 (start 29) gridBound08 := runBound08

theorem grid : Lift.gate 202 13 29 frame split 47989
    (Carrier.stop 202 schedule gridBound08) = true := by decide +kernel

theorem entered : Lift.Entry rule 47989 frame split :=
  Lift.gate_entry valid blank_chain grid

open Balance Reachability

theorem mass : Balance.test ⟨-25,-23,48,53⟩ 101 29 47989
    (Carrier.stop 202 schedule gridBound08) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 47989 ≤ 101 :=
  Balance.measured valid blank_chain mass p

theorem initial : Completion.check (Completion.make rule 101 (by decide) 0 .left) = true :=
  by decide +kernel

theorem every (M : Nat) (h : 101 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 47989 frame ∧
      Highway (fun i => orbit v (47989+i)) (Lift.period 4) (twice frame.unit) :=
  Completion.every (B:=101) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) initial M h

#print axioms bounded
#print axioms every
end Bound08
