import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder156 162 0xa00b00c00000000000100000000100200000000000100000000000000100000000100200000000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000000100000000000000100000100000100000100200300400500600000100000000000100000100000000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009 21 "" 16384 5904
#last_grid gridOrder156 runOrder156

namespace Order156
def rule := Lift.literal 161 [9, 20, 31, 42, 53, 64, 65, 67, 69, 70, 71, 73, 80, 82, 84, 86, 87, 88, 89, 91, 92, 103, 114, 125, 136, 137, 140, 141, 143, 144, 145, 146, 148, 149, 150, 153, 154, 156, 157, 158]
def split : Second.Split 9 := ⟨5,0,3,1,7,6,rfl,rfl,rfl⟩
def frame : Frame := ⟨(20,9),.north⟩
def schedule := 0xa00b00c00000000000100000000100200000000000100000000000000100000000100200000000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000000100000000000000100000100000100000100200300400500600000100000000000100000100000000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009

theorem valid : Carrier.Law rule 162 schedule :=
  Lift.checked (k:=161) (rs:=[9, 20, 31, 42, 53, 64, 65, 67, 69, 70, 71, 73, 80, 82, 84, 86, 87, 88, 89, 91, 92, 103, 114, 125, 136, 137, 140, 141, 143, 144, 145, 146, 148, 149, 150, 153, 154, 156, 157, 158]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 9 rule :=
  Lift.compatible (k:=161) (rs:=[9, 20, 31, 42, 53, 64, 65, 67, 69, 70, 71, 73, 80, 82, 84, 86, 87, 88, 89, 91, 92, 103, 114, 125, 136, 137, 140, 141, 143, 144, 145, 146, 148, 149, 150, 153, 154, 156, 157, 158]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 162 schedule 5904 (start 21) gridOrder156 := runOrder156

theorem grid : Lift.gate 162 21 21 frame split 45931
    (Carrier.stop 162 schedule gridOrder156) = true := by decide +kernel

theorem entered : Lift.Entry rule 45931 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-17,-18,41,37⟩ 161 21 45931
    (Carrier.stop 162 schedule gridOrder156) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 45931 ≤ 161 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 45931 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 158 [9, 20, 31, 42, 53, 64, 65, 67, 69, 70, 71, 73, 80, 82, 84, 86, 87, 88, 89, 91, 92, 103, 114, 125, 136, 137, 140, 141, 143, 144, 145, 146, 148, 149, 150, 153, 154, 156, 157, 158]

theorem transferred : RawEntry witness split 45931 frame ∧ Lift.Compatible 9 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 45931 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 45931 (Lift.period 9) = turns split :=
  Lift.order (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=45931) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (45931+i)) 812 (2,2) :=
  Lift.carried (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=45931) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 161 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 45931 frame ∧
      Highway (fun i => orbit v (45931+i)) (Lift.period 9) (twice frame.unit) :=
  Completion.every (B:=161) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order156
