import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder197 177 0xb00000000100200300000000100000000000100200000000100200000100200300400500600000100200000100200000000000000100000000100200000000000100000100200300400500600700800900000100200300400500600700800900a00b00000100200300400500600700800900a00000000100200000100200300400500000100200000000000000100000000000000000100000000100000000000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a 24 "" 16384 7867
#last_grid gridOrder197 runOrder197

namespace Order197
def rule := Lift.literal 176 [10, 22, 34, 46, 58, 70, 71, 72, 74, 75, 77, 78, 79, 80, 81, 83, 84, 85, 86, 89, 95, 98, 99, 110, 122, 132, 134, 135, 136, 139, 140, 142, 143, 144, 145, 148, 151, 158, 161, 162, 165, 166, 167, 169, 170, 174, 175]
def split : Second.Split 10 := ⟨1,8,10,6,0,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-18,-13),.south⟩
def schedule := 0xb00000000100200300000000100000000000100200000000100200000100200300400500600000100200000100200000000000000100000000100200000000000100000100200300400500600700800900000100200300400500600700800900a00b00000100200300400500600700800900a00000000100200000100200300400500000100200000000000000100000000000000000100000000100000000000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a

theorem valid : Carrier.Law rule 177 schedule :=
  Lift.checked (k:=176) (rs:=[10, 22, 34, 46, 58, 70, 71, 72, 74, 75, 77, 78, 79, 80, 81, 83, 84, 85, 86, 89, 95, 98, 99, 110, 122, 132, 134, 135, 136, 139, 140, 142, 143, 144, 145, 148, 151, 158, 161, 162, 165, 166, 167, 169, 170, 174, 175]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 10 rule :=
  Lift.compatible (k:=176) (rs:=[10, 22, 34, 46, 58, 70, 71, 72, 74, 75, 77, 78, 79, 80, 81, 83, 84, 85, 86, 89, 95, 98, 99, 110, 122, 132, 134, 135, 136, 139, 140, 142, 143, 144, 145, 148, 151, 158, 161, 162, 165, 166, 167, 169, 170, 174, 175]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 177 schedule 7867 (start 24) gridOrder197 := runOrder197

theorem grid : Lift.gate 177 16 24 frame split 60327
    (Carrier.stop 177 schedule gridOrder197) = true := by decide +kernel

theorem entered : Lift.Entry rule 60327 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-20,-17,46,45⟩ 176 24 60327
    (Carrier.stop 177 schedule gridOrder197) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 60327 ≤ 176 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 60327 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 175 [10, 22, 34, 46, 58, 70, 71, 72, 74, 75, 77, 78, 79, 80, 81, 83, 84, 85, 86, 89, 95, 98, 99, 110, 122, 132, 134, 135, 136, 139, 140, 142, 143, 144, 145, 148, 151, 158, 161, 162, 165, 166, 167, 169, 170, 174, 175]

theorem transferred : RawEntry witness split 60327 frame ∧ Lift.Compatible 10 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 60327 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 60327 (Lift.period 10) = turns split :=
  Lift.order (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=60327) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (60327+i)) 892 (-2,-2) :=
  Lift.carried (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=60327) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 176 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 60327 frame ∧
      Highway (fun i => orbit v (60327+i)) (Lift.period 10) (twice frame.unit) :=
  Completion.every (B:=176) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order197
