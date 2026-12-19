import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder375 157 0xb00000100200300000100200300000100200300400500000000000000100200300400500600000100200000100200300400500000100200300400500600700800900a00b00000100200300400500600700800900a00000100000000100000100200300400500600700000000100000100200300400500600700800900a00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a 20 "" 16384 2277
#last_grid gridOrder375 runOrder375

namespace Order375
def rule := Lift.literal 156 [10, 22, 34, 46, 58, 72, 83, 85, 86, 94, 96, 97, 99, 110, 122, 128, 131, 138, 139, 140, 141, 147, 151, 155]
def split : Second.Split 10 := ⟨3,7,1,4,1,9,rfl,rfl,rfl⟩
def frame : Frame := ⟨(13,18),.north⟩
def schedule := 0xb00000100200300000100200300000100200300400500000000000000100200300400500600000100200000100200300400500000100200300400500600700800900a00b00000100200300400500600700800900a00000100000000100000100200300400500600700000000100000100200300400500600700800900a00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a

theorem valid : Carrier.Law rule 157 schedule :=
  Lift.checked (k:=156) (rs:=[10, 22, 34, 46, 58, 72, 83, 85, 86, 94, 96, 97, 99, 110, 122, 128, 131, 138, 139, 140, 141, 147, 151, 155]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 10 rule :=
  Lift.compatible (k:=156) (rs:=[10, 22, 34, 46, 58, 72, 83, 85, 86, 94, 96, 97, 99, 110, 122, 128, 131, 138, 139, 140, 141, 147, 151, 155]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 157 schedule 2277 (start 20) gridOrder375 := runOrder375

theorem grid : Lift.gate 157 13 20 frame split 28453
    (Carrier.stop 157 schedule gridOrder375) = true := by decide +kernel

theorem entered : Lift.Entry rule 28453 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-16,-13,33,33⟩ 156 20 28453
    (Carrier.stop 157 schedule gridOrder375) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 28453 ≤ 156 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 28453 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 155 [10, 22, 34, 46, 58, 72, 83, 85, 86, 94, 96, 97, 99, 110, 122, 128, 131, 138, 139, 140, 141, 147, 151, 155]

theorem transferred : RawEntry witness split 28453 frame ∧ Lift.Compatible 10 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 28453 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 28453 (Lift.period 10) = turns split :=
  Lift.order (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=28453) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (28453+i)) 892 (2,2) :=
  Lift.carried (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=28453) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 156 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 28453 frame ∧
      Highway (fun i => orbit v (28453+i)) (Lift.period 10) (twice frame.unit) :=
  Completion.every (B:=156) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order375
