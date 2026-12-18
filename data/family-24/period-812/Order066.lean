import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder066 161 0xa00b00c00000100200300000000000100200000000100200000000000100000100000100200000100200000000000100000000000000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000000100000000000000100000100000100000100200300400500600000100000000000100000100000000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009 21 "" 16384 6769
#last_grid gridOrder066 runOrder066

namespace Order066
def rule := Lift.literal 160 [9, 20, 31, 42, 53, 64, 65, 67, 69, 70, 71, 73, 80, 82, 84, 86, 87, 88, 89, 91, 92, 103, 114, 125, 126, 127, 128, 130, 131, 132, 135, 138, 140, 142, 143, 144, 147, 148, 151, 152, 153, 157]
def split : Second.Split 9 := ⟨0,6,6,6,1,3,rfl,rfl,rfl⟩
def frame : Frame := ⟨(21,10),.north⟩
def schedule := 0xa00b00c00000100200300000000000100200000000100200000000000100000100000100200000100200000000000100000000000000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000000100000000000000100000100000100000100200300400500600000100000000000100000100000000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009

theorem valid : Carrier.Law rule 161 schedule :=
  Lift.checked (k:=160) (rs:=[9, 20, 31, 42, 53, 64, 65, 67, 69, 70, 71, 73, 80, 82, 84, 86, 87, 88, 89, 91, 92, 103, 114, 125, 126, 127, 128, 130, 131, 132, 135, 138, 140, 142, 143, 144, 147, 148, 151, 152, 153, 157]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 9 rule :=
  Lift.compatible (k:=160) (rs:=[9, 20, 31, 42, 53, 64, 65, 67, 69, 70, 71, 73, 80, 82, 84, 86, 87, 88, 89, 91, 92, 103, 114, 125, 126, 127, 128, 130, 131, 132, 135, 138, 140, 142, 143, 144, 147, 148, 151, 152, 153, 157]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 161 schedule 6769 (start 21) gridOrder066 := runOrder066

theorem grid : Lift.gate 161 20 21 frame split 52201
    (Carrier.stop 161 schedule gridOrder066) = true := by decide +kernel

theorem entered : Lift.Entry rule 52201 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-17,-24,42,43⟩ 160 21 52201
    (Carrier.stop 161 schedule gridOrder066) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 52201 ≤ 160 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 52201 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 157 [9, 20, 31, 42, 53, 64, 65, 67, 69, 70, 71, 73, 80, 82, 84, 86, 87, 88, 89, 91, 92, 103, 114, 125, 126, 127, 128, 130, 131, 132, 135, 138, 140, 142, 143, 144, 147, 148, 151, 152, 153, 157]

theorem transferred : RawEntry witness split 52201 frame ∧ Lift.Compatible 9 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 52201 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 52201 (Lift.period 9) = turns split :=
  Lift.order (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=52201) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (52201+i)) 812 (2,2) :=
  Lift.carried (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=52201) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 160 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 52201 frame ∧
      Highway (fun i => orbit v (52201+i)) (Lift.period 9) (twice frame.unit) :=
  Completion.every (B:=160) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order066
