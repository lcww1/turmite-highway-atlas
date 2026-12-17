import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder6x73 146 0x500600700800900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d000001002003004005000001002003004005000001002003004005000001002003004000001000001002003004005006007008000001002000000001002003004005000001002003004005000001002003004005000001002003004005000001002003004005000001002003004 21 "" 16384 2880
#last_grid gridOrder6x73 runOrder6x73

namespace Order6x73
def rule := Lift.literal 145 [4, 10, 16, 22, 28, 34, 35, 38, 47, 49, 54, 60, 66, 72]
def split : Second.Split 4 := ⟨0,1,4,1,1,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(22,11),.north⟩
def schedule := 0x500600700800900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d000001002003004005000001002003004005000001002003004005000001002003004000001000001002003004005006007008000001002000000001002003004005000001002003004005000001002003004005000001002003004005000001002003004005000001002003004

theorem valid : Carrier.Law rule 146 schedule :=
  Lift.checked (k:=145) (rs:=[4, 10, 16, 22, 28, 34, 35, 38, 47, 49, 54, 60, 66, 72]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 4 rule :=
  Lift.compatible (k:=145) (rs:=[4, 10, 16, 22, 28, 34, 35, 38, 47, 49, 54, 60, 66, 72]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 146 schedule 2880 (start 21) gridOrder6x73 := runOrder6x73

theorem grid : Lift.gate 146 18 21 frame split 17919
    (Carrier.stop 146 schedule gridOrder6x73) = true := by decide +kernel

theorem entered : Lift.Entry rule 17919 frame split :=
  Lift.gate_entry valid blank_chain grid

open Balance Reachability

theorem mass : Balance.test ⟨-17,-18,42,36⟩ 73 21 17919
    (Carrier.stop 146 schedule gridOrder6x73) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 17919 ≤ 73 :=
  Balance.measured valid blank_chain mass p

theorem initial : Completion.check (Completion.make rule 73 (by decide) 0 .left) = true :=
  by decide +kernel

theorem every (M : Nat) (h : 73 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 17919 frame ∧
      Highway (fun i => orbit v (17919+i)) (Lift.period 4) (twice frame.unit) :=
  Completion.every (B:=73) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) initial M h

#print axioms bounded
#print axioms every
end Order6x73
