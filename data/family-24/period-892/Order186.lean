import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder186 141 0xb00000000000000000100200000100000000000100200300400500000100000100000100200300400500600700000100200300400500600700800900a00000100000000100000100200000100200000100200000100000100200300000000100200300400500000100000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a 19 "" 16384 3135
#last_grid gridOrder186 runOrder186

namespace Order186
def rule := Lift.literal 140 [10, 22, 34, 46, 58, 69, 70, 72, 78, 79, 83, 85, 88, 91, 94, 96, 97, 99, 110, 118, 120, 122, 128, 129, 130, 132, 135, 136, 137, 138, 139]
def split : Second.Split 10 := ⟨1,7,10,6,1,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-4,-21),.south⟩
def schedule := 0xb00000000000000000100200000100000000000100200300400500000100000100000100200300400500600700000100200300400500600700800900a00000100000000100000100200000100200000100200000100000100200300000000100200300400500000100000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a

theorem valid : Carrier.Law rule 141 schedule :=
  Lift.checked (k:=140) (rs:=[10, 22, 34, 46, 58, 69, 70, 72, 78, 79, 83, 85, 88, 91, 94, 96, 97, 99, 110, 118, 120, 122, 128, 129, 130, 132, 135, 136, 137, 138, 139]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 10 rule :=
  Lift.compatible (k:=140) (rs:=[10, 22, 34, 46, 58, 69, 70, 72, 78, 79, 83, 85, 88, 91, 94, 96, 97, 99, 110, 118, 120, 122, 128, 129, 130, 132, 135, 136, 137, 138, 139]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 141 schedule 3135 (start 19) gridOrder186 := runOrder186

theorem grid : Lift.gate 141 14 19 frame split 33635
    (Carrier.stop 141 schedule gridOrder186) = true := by decide +kernel

theorem entered : Lift.Entry rule 33635 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-15,-23,36,35⟩ 140 19 33635
    (Carrier.stop 141 schedule gridOrder186) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 33635 ≤ 140 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 33635 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 139 [10, 22, 34, 46, 58, 69, 70, 72, 78, 79, 83, 85, 88, 91, 94, 96, 97, 99, 110, 118, 120, 122, 128, 129, 130, 132, 135, 136, 137, 138, 139]

theorem transferred : RawEntry witness split 33635 frame ∧ Lift.Compatible 10 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 33635 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 33635 (Lift.period 10) = turns split :=
  Lift.order (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=33635) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (33635+i)) 892 (-2,-2) :=
  Lift.carried (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=33635) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 140 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 33635 frame ∧
      Highway (fun i => orbit v (33635+i)) (Lift.period 10) (twice frame.unit) :=
  Completion.every (B:=140) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order186
