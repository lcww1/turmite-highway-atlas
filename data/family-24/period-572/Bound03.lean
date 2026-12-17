import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runBound03 212 0x700800900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f05005105205305405505605705805905a05b05c05d05e05f06006106206306406506606706806906a06b06c06d06e06f070071072073000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007008000001002000000001000000000000001002000001002000000000000001002000001000000001002003004005006000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006 20 "" 16384 6210
#last_grid gridBound03 runBound03

namespace Bound03
def rule := Lift.literal 211 [6, 14, 22, 30, 38, 45, 46, 48, 51, 52, 53, 54, 57, 60, 61, 62, 63, 65, 66, 69, 78, 86, 94, 102]
def split : Second.Split 6 := ⟨0,0,3,3,4,3,rfl,rfl,rfl⟩
def frame : Frame := ⟨(17,-15),.east⟩
def schedule := 0x700800900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f05005105205305405505605705805905a05b05c05d05e05f06006106206306406506606706806906a06b06c06d06e06f070071072073000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007008000001002000000001000000000000001002000001002000000000000001002000001000000001002003004005006000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006

theorem valid : Carrier.Law rule 212 schedule :=
  Lift.checked (k:=211) (rs:=[6, 14, 22, 30, 38, 45, 46, 48, 51, 52, 53, 54, 57, 60, 61, 62, 63, 65, 66, 69, 78, 86, 94, 102]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 6 rule :=
  Lift.compatible (k:=211) (rs:=[6, 14, 22, 30, 38, 45, 46, 48, 51, 52, 53, 54, 57, 60, 61, 62, 63, 65, 66, 69, 78, 86, 94, 102]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 212 schedule 6210 (start 20) gridBound03 := runBound03

theorem grid : Lift.gate 212 15 20 frame split 37406
    (Carrier.stop 212 schedule gridBound03) = true := by decide +kernel

theorem entered : Lift.Entry rule 37406 frame split :=
  Lift.gate_entry valid blank_chain grid

open Balance Reachability

theorem mass : Balance.test ⟨-16,-18,41,44⟩ 106 20 37406
    (Carrier.stop 212 schedule gridBound03) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 37406 ≤ 106 :=
  Balance.measured valid blank_chain mass p

theorem initial : Completion.check (Completion.make rule 106 (by decide) 0 .left) = true :=
  by decide +kernel

theorem every (M : Nat) (h : 106 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 37406 frame ∧
      Highway (fun i => orbit v (37406+i)) (Lift.period 6) (twice frame.unit) :=
  Completion.every (B:=106) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) initial M h

#print axioms bounded
#print axioms every
end Bound03
