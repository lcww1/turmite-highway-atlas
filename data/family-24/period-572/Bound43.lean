import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runBound43 204 0x700800900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f05005105205305405505605705805905a05b05c05d05e05f06006106206306406506606706806906a06b06c06d06e06f070071072073000001002003004005006007000001002003004005006007000001002003004005006007008000000001000000000000001002000000001002000001002003000000001000000000000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006 25 "" 16384 5345
#last_grid gridBound43 runBound43

namespace Bound43
def rule := Lift.literal 203 [6, 14, 22, 30, 38, 46, 47, 48, 49, 51, 52, 56, 59, 60, 63, 64, 65, 66, 68, 69, 78, 86, 94]
def split : Second.Split 6 := ⟨2,3,5,1,1,1,rfl,rfl,rfl⟩
def frame : Frame := ⟨(20,2),.east⟩
def schedule := 0x700800900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f05005105205305405505605705805905a05b05c05d05e05f06006106206306406506606706806906a06b06c06d06e06f070071072073000001002003004005006007000001002003004005006007000001002003004005006007008000000001000000000000001002000000001002000001002003000000001000000000000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006

theorem valid : Carrier.Law rule 204 schedule :=
  Lift.checked (k:=203) (rs:=[6, 14, 22, 30, 38, 46, 47, 48, 49, 51, 52, 56, 59, 60, 63, 64, 65, 66, 68, 69, 78, 86, 94]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 6 rule :=
  Lift.compatible (k:=203) (rs:=[6, 14, 22, 30, 38, 46, 47, 48, 49, 51, 52, 56, 59, 60, 63, 64, 65, 66, 68, 69, 78, 86, 94]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 204 schedule 5345 (start 25) gridBound43 := runBound43

theorem grid : Lift.gate 204 29 25 frame split 34648
    (Carrier.stop 204 schedule gridBound43) = true := by decide +kernel

theorem entered : Lift.Entry rule 34648 frame split :=
  Lift.gate_entry valid blank_chain grid

open Balance Reachability

theorem mass : Balance.test ⟨-21,-15,46,39⟩ 102 25 34648
    (Carrier.stop 204 schedule gridBound43) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 34648 ≤ 102 :=
  Balance.measured valid blank_chain mass p

theorem initial : Completion.check (Completion.make rule 102 (by decide) 0 .left) = true :=
  by decide +kernel

theorem every (M : Nat) (h : 102 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 34648 frame ∧
      Highway (fun i => orbit v (34648+i)) (Lift.period 6) (twice frame.unit) :=
  Completion.every (B:=102) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) initial M h

#print axioms bounded
#print axioms every
end Bound43
