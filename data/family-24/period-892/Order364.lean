import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder364 162 0xb00c00d00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00000100000100000100000000100000100000000100200300000000100000100000100200300000000100000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a 11 "" 16384 2014
#last_grid gridOrder364 runOrder364

namespace Order364
def rule := Lift.literal 161 [10, 22, 34, 46, 58, 69, 70, 71, 73, 74, 78, 80, 82, 83, 87, 88, 90, 92, 93, 95, 97, 99, 110, 122, 134, 146, 158]
def split : Second.Split 10 := ⟨3,6,1,4,2,9,rfl,rfl,rfl⟩
def frame : Frame := ⟨(21,-9),.east⟩
def schedule := 0xb00c00d00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00000100000100000100000000100000100000000100200300000000100000100000100200300000000100000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a

theorem valid : Carrier.Law rule 162 schedule :=
  Lift.checked (k:=161) (rs:=[10, 22, 34, 46, 58, 69, 70, 71, 73, 74, 78, 80, 82, 83, 87, 88, 90, 92, 93, 95, 97, 99, 110, 122, 134, 146, 158]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 10 rule :=
  Lift.compatible (k:=161) (rs:=[10, 22, 34, 46, 58, 69, 70, 71, 73, 74, 78, 80, 82, 83, 87, 88, 90, 92, 93, 95, 97, 99, 110, 122, 134, 146, 158]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 162 schedule 2014 (start 11) gridOrder364 := runOrder364

theorem grid : Lift.gate 162 16 11 frame split 20974
    (Carrier.stop 162 schedule gridOrder364) = true := by decide +kernel

theorem entered : Lift.Entry rule 20974 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-7,-13,30,27⟩ 161 11 20974
    (Carrier.stop 162 schedule gridOrder364) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 20974 ≤ 161 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 20974 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 99 [10, 22, 34, 46, 58, 69, 70, 71, 73, 74, 78, 80, 82, 83, 87, 88, 90, 92, 93, 95, 97, 99]

theorem transferred : RawEntry witness split 20974 frame ∧ Lift.Compatible 10 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 20974 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 20974 (Lift.period 10) = turns split :=
  Lift.order (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=20974) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (20974+i)) 892 (2,-2) :=
  Lift.carried (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=20974) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 161 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 20974 frame ∧
      Highway (fun i => orbit v (20974+i)) (Lift.period 10) (twice frame.unit) :=
  Completion.every (B:=161) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order364
