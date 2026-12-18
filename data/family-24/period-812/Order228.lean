import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder228 100 0xa00b00000000100200000000100200000100200300000000100200300000000100000000100200300400500600700000000100000000000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009 11 "" 16384 1345
#last_grid gridOrder228 runOrder228

namespace Order228
def rule := Lift.literal 99 [9, 20, 31, 42, 53, 63, 64, 65, 67, 68, 76, 77, 79, 80, 84, 85, 89, 92, 93, 96, 97]
def split : Second.Split 9 := ⟨2,6,8,4,1,1,rfl,rfl,rfl⟩
def frame : Frame := ⟨(0,-17),.south⟩
def schedule := 0xa00b00000000100200000000100200000100200300000000100200300000000100000000100200300400500600700000000100000000000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009

theorem valid : Carrier.Law rule 100 schedule :=
  Lift.checked (k:=99) (rs:=[9, 20, 31, 42, 53, 63, 64, 65, 67, 68, 76, 77, 79, 80, 84, 85, 89, 92, 93, 96, 97]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 9 rule :=
  Lift.compatible (k:=99) (rs:=[9, 20, 31, 42, 53, 63, 64, 65, 67, 68, 76, 77, 79, 80, 84, 85, 89, 92, 93, 96, 97]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 100 schedule 1345 (start 11) gridOrder228 := runOrder228

theorem grid : Lift.gate 100 13 11 frame split 13971
    (Carrier.stop 100 schedule gridOrder228) = true := by decide +kernel

theorem entered : Lift.Entry rule 13971 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-7,-18,22,26⟩ 99 11 13971
    (Carrier.stop 100 schedule gridOrder228) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 13971 ≤ 99 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 13971 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 97 [9, 20, 31, 42, 53, 63, 64, 65, 67, 68, 76, 77, 79, 80, 84, 85, 89, 92, 93, 96, 97]

theorem transferred : RawEntry witness split 13971 frame ∧ Lift.Compatible 9 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 13971 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 13971 (Lift.period 9) = turns split :=
  Lift.order (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=13971) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (13971+i)) 812 (-2,-2) :=
  Lift.carried (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=13971) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 99 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 13971 frame ∧
      Highway (fun i => orbit v (13971+i)) (Lift.period 9) (twice frame.unit) :=
  Completion.every (B:=99) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order228
