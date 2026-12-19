import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder379 120 0xb00000100000000000100000100200000100200000000100000100200000000100200300400500000100200000000100200000100000000000000000000000000100000100000100200000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a 20 "" 16384 2759
#last_grid gridOrder379 runOrder379

namespace Order379
def rule := Lift.literal 119 [10, 22, 34, 46, 58, 69, 70, 73, 75, 77, 78, 79, 80, 81, 82, 83, 84, 86, 89, 90, 93, 99, 100, 103, 105, 106, 109, 112, 114, 115, 116, 118]
def split : Second.Split 10 := ⟨4,1,5,3,7,5,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-15,15),.west⟩
def schedule := 0xb00000100000000000100000100200000100200000000100000100200000000100200300400500000100200000000100200000100000000000000000000000000100000100000100200000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a

theorem valid : Carrier.Law rule 120 schedule :=
  Lift.checked (k:=119) (rs:=[10, 22, 34, 46, 58, 69, 70, 73, 75, 77, 78, 79, 80, 81, 82, 83, 84, 86, 89, 90, 93, 99, 100, 103, 105, 106, 109, 112, 114, 115, 116, 118]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 10 rule :=
  Lift.compatible (k:=119) (rs:=[10, 22, 34, 46, 58, 69, 70, 73, 75, 77, 78, 79, 80, 81, 82, 83, 84, 86, 89, 90, 93, 99, 100, 103, 105, 106, 109, 112, 114, 115, 116, 118]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 120 schedule 2759 (start 20) gridOrder379 := runOrder379

theorem grid : Lift.gate 120 15 20 frame split 24110
    (Carrier.stop 120 schedule gridOrder379) = true := by decide +kernel

theorem entered : Lift.Entry rule 24110 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-16,-11,32,30⟩ 119 20 24110
    (Carrier.stop 120 schedule gridOrder379) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 24110 ≤ 119 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 24110 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 118 [10, 22, 34, 46, 58, 69, 70, 73, 75, 77, 78, 79, 80, 81, 82, 83, 84, 86, 89, 90, 93, 99, 100, 103, 105, 106, 109, 112, 114, 115, 116, 118]

theorem transferred : RawEntry witness split 24110 frame ∧ Lift.Compatible 10 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 24110 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 24110 (Lift.period 10) = turns split :=
  Lift.order (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=24110) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (24110+i)) 892 (-2,2) :=
  Lift.carried (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=24110) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 119 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 24110 frame ∧
      Highway (fun i => orbit v (24110+i)) (Lift.period 10) (twice frame.unit) :=
  Completion.every (B:=119) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order379
