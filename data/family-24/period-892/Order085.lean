import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder085 176 0xb00c00d00000000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00000000100200300000100200300000000000100000100200000100200000000000000000100200300000000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a 27 "" 16384 8224
#last_grid gridOrder085 runOrder085

namespace Order085
def rule := Lift.literal 175 [10, 22, 34, 46, 58, 69, 70, 71, 72, 76, 77, 78, 79, 80, 83, 86, 88, 89, 90, 94, 98, 99, 110, 122, 134, 146, 158, 169, 170, 171, 172]
def split : Second.Split 10 := ⟨0,7,8,7,1,2,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-6,18),.west⟩
def schedule := 0xb00c00d00000000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00000000100200300000100200300000000000100000100200000100200000000000000000100200300000000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a

theorem valid : Carrier.Law rule 176 schedule :=
  Lift.checked (k:=175) (rs:=[10, 22, 34, 46, 58, 69, 70, 71, 72, 76, 77, 78, 79, 80, 83, 86, 88, 89, 90, 94, 98, 99, 110, 122, 134, 146, 158, 169, 170, 171, 172]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 10 rule :=
  Lift.compatible (k:=175) (rs:=[10, 22, 34, 46, 58, 69, 70, 71, 72, 76, 77, 78, 79, 80, 83, 86, 88, 89, 90, 94, 98, 99, 110, 122, 134, 146, 158, 169, 170, 171, 172]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 176 schedule 8224 (start 27) gridOrder085 := runOrder085

theorem grid : Lift.gate 176 15 27 frame split 61400
    (Carrier.stop 176 schedule gridOrder085) = true := by decide +kernel

theorem entered : Lift.Entry rule 61400 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-23,-21,42,43⟩ 175 27 61400
    (Carrier.stop 176 schedule gridOrder085) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 61400 ≤ 175 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 61400 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 99 [10, 22, 34, 46, 58, 69, 70, 71, 72, 76, 77, 78, 79, 80, 83, 86, 88, 89, 90, 94, 98, 99]

theorem transferred : RawEntry witness split 61400 frame ∧ Lift.Compatible 10 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 61400 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 61400 (Lift.period 10) = turns split :=
  Lift.order (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=61400) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (61400+i)) 892 (-2,2) :=
  Lift.carried (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=61400) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 175 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 61400 frame ∧
      Highway (fun i => orbit v (61400+i)) (Lift.period 10) (twice frame.unit) :=
  Completion.every (B:=175) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order085
