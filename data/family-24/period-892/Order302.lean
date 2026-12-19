import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder302 140 0xb00c00000000000100000000100200300400000100000000100200300400500600000000100200000000100000100200300000000000100000100000000100200300400500000100200000000100200000100000000000000000000000000100000100000100200000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a 21 "" 16384 3502
#last_grid gridOrder302 runOrder302

namespace Order302
def rule := Lift.literal 139 [10, 22, 34, 46, 58, 69, 70, 73, 75, 77, 78, 79, 80, 81, 82, 83, 84, 86, 89, 90, 93, 99, 100, 102, 104, 105, 106, 110, 112, 113, 116, 117, 124, 125, 127, 132, 133, 135, 136, 137]
def split : Second.Split 10 := ⟨3,0,5,4,8,5,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-16,16),.west⟩
def schedule := 0xb00c00000000000100000000100200300400000100000000100200300400500600000000100200000000100000100200300000000000100000100000000100200300400500000100200000000100200000100000000000000000000000000100000100000100200000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a

theorem valid : Carrier.Law rule 140 schedule :=
  Lift.checked (k:=139) (rs:=[10, 22, 34, 46, 58, 69, 70, 73, 75, 77, 78, 79, 80, 81, 82, 83, 84, 86, 89, 90, 93, 99, 100, 102, 104, 105, 106, 110, 112, 113, 116, 117, 124, 125, 127, 132, 133, 135, 136, 137]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 10 rule :=
  Lift.compatible (k:=139) (rs:=[10, 22, 34, 46, 58, 69, 70, 73, 75, 77, 78, 79, 80, 81, 82, 83, 84, 86, 89, 90, 93, 99, 100, 102, 104, 105, 106, 110, 112, 113, 116, 117, 124, 125, 127, 132, 133, 135, 136, 137]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 140 schedule 3502 (start 21) gridOrder302 := runOrder302

theorem grid : Lift.gate 140 15 21 frame split 29452
    (Carrier.stop 140 schedule gridOrder302) = true := by decide +kernel

theorem entered : Lift.Entry rule 29452 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-17,-11,32,31⟩ 139 21 29452
    (Carrier.stop 140 schedule gridOrder302) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 29452 ≤ 139 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 29452 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 137 [10, 22, 34, 46, 58, 69, 70, 73, 75, 77, 78, 79, 80, 81, 82, 83, 84, 86, 89, 90, 93, 99, 100, 102, 104, 105, 106, 110, 112, 113, 116, 117, 124, 125, 127, 132, 133, 135, 136, 137]

theorem transferred : RawEntry witness split 29452 frame ∧ Lift.Compatible 10 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 29452 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 29452 (Lift.period 10) = turns split :=
  Lift.order (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=29452) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (29452+i)) 892 (-2,2) :=
  Lift.carried (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=29452) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 139 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 29452 frame ∧
      Highway (fun i => orbit v (29452+i)) (Lift.period 10) (twice frame.unit) :=
  Completion.every (B:=139) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order302
