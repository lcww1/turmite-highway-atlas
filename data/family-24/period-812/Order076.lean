import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder076 140 0xa00b00c00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00b00c00000000000100200000000000000000100200300400000100000100200000000100000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009 33 "" 16384 4608
#last_grid gridOrder076 runOrder076

namespace Order076
def rule := Lift.literal 139 [9, 20, 31, 42, 53, 67, 68, 70, 71, 74, 76, 81, 82, 83, 84, 85, 88, 89, 90, 103, 114, 125, 136]
def split : Second.Split 9 := ⟨0,7,6,6,0,3,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-28,0),.west⟩
def schedule := 0xa00b00c00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00b00c00000000000100200000000000000000100200300400000100000100200000000100000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009

theorem valid : Carrier.Law rule 140 schedule :=
  Lift.checked (k:=139) (rs:=[9, 20, 31, 42, 53, 67, 68, 70, 71, 74, 76, 81, 82, 83, 84, 85, 88, 89, 90, 103, 114, 125, 136]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 9 rule :=
  Lift.compatible (k:=139) (rs:=[9, 20, 31, 42, 53, 67, 68, 70, 71, 74, 76, 81, 82, 83, 84, 85, 88, 89, 90, 103, 114, 125, 136]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 140 schedule 4608 (start 33) gridOrder076 := runOrder076

theorem grid : Lift.gate 140 30 33 frame split 46100
    (Carrier.stop 140 schedule gridOrder076) = true := by decide +kernel

theorem entered : Lift.Entry rule 46100 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-29,-21,42,40⟩ 139 33 46100
    (Carrier.stop 140 schedule gridOrder076) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 46100 ≤ 139 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 46100 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 93 [9, 20, 31, 42, 53, 67, 68, 70, 71, 74, 76, 81, 82, 83, 84, 85, 88, 89, 90]

theorem transferred : RawEntry witness split 46100 frame ∧ Lift.Compatible 9 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 46100 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 46100 (Lift.period 9) = turns split :=
  Lift.order (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=46100) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (46100+i)) 812 (-2,2) :=
  Lift.carried (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=46100) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 139 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 46100 frame ∧
      Highway (fun i => orbit v (46100+i)) (Lift.period 9) (twice frame.unit) :=
  Completion.every (B:=139) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order076
