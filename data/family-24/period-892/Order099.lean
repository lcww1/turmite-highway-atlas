import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder099 175 0xb00000100000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00000000000000100200300400500000100200000000000100200300400000100000000100200000000100000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a 18 "" 16384 4419
#last_grid gridOrder099 runOrder099

namespace Order099
def rule := Lift.literal 174 [10, 22, 34, 46, 58, 69, 70, 71, 73, 74, 77, 78, 80, 85, 86, 87, 90, 96, 97, 98, 99, 110, 122, 134, 146, 158, 169, 170, 171, 173]
def split : Second.Split 10 := ⟨6,8,10,1,0,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(0,-17),.south⟩
def schedule := 0xb00000100000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00000000000000100200300400500000100200000000000100200300400000100000000100200000000100000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a

theorem valid : Carrier.Law rule 175 schedule :=
  Lift.checked (k:=174) (rs:=[10, 22, 34, 46, 58, 69, 70, 71, 73, 74, 77, 78, 80, 85, 86, 87, 90, 96, 97, 98, 99, 110, 122, 134, 146, 158, 169, 170, 171, 173]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 10 rule :=
  Lift.compatible (k:=174) (rs:=[10, 22, 34, 46, 58, 69, 70, 71, 73, 74, 77, 78, 80, 85, 86, 87, 90, 96, 97, 98, 99, 110, 122, 134, 146, 158, 169, 170, 171, 173]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 175 schedule 4419 (start 18) gridOrder099 := runOrder099

theorem grid : Lift.gate 175 13 18 frame split 42427
    (Carrier.stop 175 schedule gridOrder099) = true := by decide +kernel

theorem entered : Lift.Entry rule 42427 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-14,-18,43,35⟩ 174 18 42427
    (Carrier.stop 175 schedule gridOrder099) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 42427 ≤ 174 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 42427 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 99 [10, 22, 34, 46, 58, 69, 70, 71, 73, 74, 77, 78, 80, 85, 86, 87, 90, 96, 97, 98, 99]

theorem transferred : RawEntry witness split 42427 frame ∧ Lift.Compatible 10 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 42427 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 42427 (Lift.period 10) = turns split :=
  Lift.order (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=42427) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (42427+i)) 892 (-2,-2) :=
  Lift.carried (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=42427) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 174 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 42427 frame ∧
      Highway (fun i => orbit v (42427+i)) (Lift.period 10) (twice frame.unit) :=
  Completion.every (B:=174) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order099
