import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder267 158 0xa00000100000100200300400500000100200300400500600700800900a00b00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900000100000100000000000000000000000100200300000000100000000000100200000100000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009 14 "" 16384 3018
#last_grid gridOrder267 runOrder267

namespace Order267
def rule := Lift.literal 157 [9, 20, 31, 42, 53, 69, 71, 74, 75, 76, 78, 79, 83, 84, 85, 86, 87, 88, 89, 91, 93, 103, 114, 125, 136, 148, 154, 156]
def split : Second.Split 9 := ⟨3,2,7,3,5,2,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-8,22),.west⟩
def schedule := 0xa00000100000100200300400500000100200300400500600700800900a00b00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900000100000100000000000000000000000100200300000000100000000000100200000100000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009

theorem valid : Carrier.Law rule 158 schedule :=
  Lift.checked (k:=157) (rs:=[9, 20, 31, 42, 53, 69, 71, 74, 75, 76, 78, 79, 83, 84, 85, 86, 87, 88, 89, 91, 93, 103, 114, 125, 136, 148, 154, 156]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 9 rule :=
  Lift.compatible (k:=157) (rs:=[9, 20, 31, 42, 53, 69, 71, 74, 75, 76, 78, 79, 83, 84, 85, 86, 87, 88, 89, 91, 93, 103, 114, 125, 136, 148, 154, 156]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 158 schedule 3018 (start 14) gridOrder267 := runOrder267

theorem grid : Lift.gate 158 15 14 frame split 25452
    (Carrier.stop 158 schedule gridOrder267) = true := by decide +kernel

theorem entered : Lift.Entry rule 25452 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-10,-10,23,36⟩ 157 14 25452
    (Carrier.stop 158 schedule gridOrder267) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 25452 ≤ 157 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 25452 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 156 [9, 20, 31, 42, 53, 69, 71, 74, 75, 76, 78, 79, 83, 84, 85, 86, 87, 88, 89, 91, 93, 103, 114, 125, 136, 148, 154, 156]

theorem transferred : RawEntry witness split 25452 frame ∧ Lift.Compatible 9 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 25452 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 25452 (Lift.period 9) = turns split :=
  Lift.order (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=25452) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (25452+i)) 812 (-2,2) :=
  Lift.carried (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=25452) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 157 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 25452 frame ∧
      Highway (fun i => orbit v (25452+i)) (Lift.period 9) (twice frame.unit) :=
  Completion.every (B:=157) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order267
