import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder227 188 0xa00b00000100200300400500600700800900a00000100000100200300400000000000000000100000000000100000100200000000100000000100200000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000000100000000100000000000000000100200000000100000100200000100200300400000100200300400000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009 15 "" 16384 5021
#last_grid gridOrder227 runOrder227

namespace Order227
def rule := Lift.literal 187 [9, 20, 31, 42, 53, 63, 68, 73, 76, 78, 79, 82, 83, 84, 85, 86, 88, 89, 91, 92, 103, 114, 125, 136, 147, 150, 151, 153, 154, 157, 159, 160, 161, 163, 164, 165, 166, 167, 172, 174, 185]
def split : Second.Split 9 := ⟨4,1,2,2,6,7,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-8,-13),.south⟩
def schedule := 0xa00b00000100200300400500600700800900a00000100000100200300400000000000000000100000000000100000100200000000100000000100200000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000000100000000100000000000000000100200000000100000100200000100200300400000100200300400000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009

theorem valid : Carrier.Law rule 188 schedule :=
  Lift.checked (k:=187) (rs:=[9, 20, 31, 42, 53, 63, 68, 73, 76, 78, 79, 82, 83, 84, 85, 86, 88, 89, 91, 92, 103, 114, 125, 136, 147, 150, 151, 153, 154, 157, 159, 160, 161, 163, 164, 165, 166, 167, 172, 174, 185]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 9 rule :=
  Lift.compatible (k:=187) (rs:=[9, 20, 31, 42, 53, 63, 68, 73, 76, 78, 79, 82, 83, 84, 85, 86, 88, 89, 91, 92, 103, 114, 125, 136, 147, 150, 151, 153, 154, 157, 159, 160, 161, 163, 164, 165, 166, 167, 172, 174, 185]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 188 schedule 5021 (start 15) gridOrder227 := runOrder227

theorem grid : Lift.gate 188 15 15 frame split 38699
    (Carrier.stop 188 schedule gridOrder227) = true := by decide +kernel

theorem entered : Lift.Entry rule 38699 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-11,-16,30,33⟩ 187 15 38699
    (Carrier.stop 188 schedule gridOrder227) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 38699 ≤ 187 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 38699 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 175 [9, 20, 31, 42, 53, 63, 68, 73, 76, 78, 79, 82, 83, 84, 85, 86, 88, 89, 91, 92, 103, 114, 125, 136, 147, 150, 151, 153, 154, 157, 159, 160, 161, 163, 164, 165, 166, 167, 172, 174]

theorem transferred : RawEntry witness split 38699 frame ∧ Lift.Compatible 9 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 38699 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 38699 (Lift.period 9) = turns split :=
  Lift.order (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=38699) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (38699+i)) 812 (-2,-2) :=
  Lift.carried (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=38699) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 187 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 38699 frame ∧
      Highway (fun i => orbit v (38699+i)) (Lift.period 9) (twice frame.unit) :=
  Completion.every (B:=187) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order227
