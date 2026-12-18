import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder248 95 0xa00b00000100200000000000000000100000000100000100000000100000000000100200000000100200300400000000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009 18 "" 16384 2459
#last_grid gridOrder248 runOrder248

namespace Order248
def rule := Lift.literal 94 [9, 20, 31, 42, 53, 63, 64, 69, 70, 73, 74, 75, 77, 78, 80, 82, 83, 85, 86, 87, 88, 89, 92]
def split : Second.Split 9 := ⟨3,0,8,3,7,1,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-13,19),.west⟩
def schedule := 0xa00b00000100200000000000000000100000000100000100000000100000000000100200000000100200300400000000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009

theorem valid : Carrier.Law rule 95 schedule :=
  Lift.checked (k:=94) (rs:=[9, 20, 31, 42, 53, 63, 64, 69, 70, 73, 74, 75, 77, 78, 80, 82, 83, 85, 86, 87, 88, 89, 92]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 9 rule :=
  Lift.compatible (k:=94) (rs:=[9, 20, 31, 42, 53, 63, 64, 69, 70, 73, 74, 75, 77, 78, 80, 82, 83, 85, 86, 87, 88, 89, 92]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 95 schedule 2459 (start 18) gridOrder248 := runOrder248

theorem grid : Lift.gate 95 15 18 frame split 24562
    (Carrier.stop 95 schedule gridOrder248) = true := by decide +kernel

theorem entered : Lift.Entry rule 24562 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-14,-14,26,37⟩ 94 18 24562
    (Carrier.stop 95 schedule gridOrder248) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 24562 ≤ 94 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 24562 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 92 [9, 20, 31, 42, 53, 63, 64, 69, 70, 73, 74, 75, 77, 78, 80, 82, 83, 85, 86, 87, 88, 89, 92]

theorem transferred : RawEntry witness split 24562 frame ∧ Lift.Compatible 9 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 24562 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 24562 (Lift.period 9) = turns split :=
  Lift.order (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=24562) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (24562+i)) 812 (-2,2) :=
  Lift.carried (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=24562) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 94 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 24562 frame ∧
      Highway (fun i => orbit v (24562+i)) (Lift.period 9) (twice frame.unit) :=
  Completion.every (B:=94) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order248
