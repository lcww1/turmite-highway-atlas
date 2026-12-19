import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder038 155 0xb00000000000100200000100000000000000000100000000000000100000000100000100000000100200300400500600700800900000000000000100000000000100200300000100200300400500000100200000100200300400500000100200000000100200000100000000000000000000000000100000100000100200000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a 20 "" 16384 5355
#last_grid gridOrder038 runOrder038

namespace Order038
def rule := Lift.literal 154 [10, 22, 34, 46, 58, 69, 70, 73, 75, 77, 78, 79, 80, 81, 82, 83, 84, 86, 89, 90, 93, 99, 102, 108, 112, 113, 114, 116, 117, 118, 119, 129, 130, 132, 134, 135, 137, 138, 139, 140, 142, 143, 144, 145, 146, 148, 151, 152, 153]
def split : Second.Split 10 := ⟨0,3,5,7,5,5,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-15,15),.west⟩
def schedule := 0xb00000000000100200000100000000000000000100000000000000100000000100000100000000100200300400500600700800900000000000000100000000000100200300000100200300400500000100200000100200300400500000100200000000100200000100000000000000000000000000100000100000100200000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a

theorem valid : Carrier.Law rule 155 schedule :=
  Lift.checked (k:=154) (rs:=[10, 22, 34, 46, 58, 69, 70, 73, 75, 77, 78, 79, 80, 81, 82, 83, 84, 86, 89, 90, 93, 99, 102, 108, 112, 113, 114, 116, 117, 118, 119, 129, 130, 132, 134, 135, 137, 138, 139, 140, 142, 143, 144, 145, 146, 148, 151, 152, 153]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 10 rule :=
  Lift.compatible (k:=154) (rs:=[10, 22, 34, 46, 58, 69, 70, 73, 75, 77, 78, 79, 80, 81, 82, 83, 84, 86, 89, 90, 93, 99, 102, 108, 112, 113, 114, 116, 117, 118, 119, 129, 130, 132, 134, 135, 137, 138, 139, 140, 142, 143, 144, 145, 146, 148, 151, 152, 153]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 155 schedule 5355 (start 20) gridOrder038 := runOrder038

theorem grid : Lift.gate 155 15 20 frame split 39886
    (Carrier.stop 155 schedule gridOrder038) = true := by decide +kernel

theorem entered : Lift.Entry rule 39886 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-16,-15,39,34⟩ 154 20 39886
    (Carrier.stop 155 schedule gridOrder038) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 39886 ≤ 154 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 39886 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 153 [10, 22, 34, 46, 58, 69, 70, 73, 75, 77, 78, 79, 80, 81, 82, 83, 84, 86, 89, 90, 93, 99, 102, 108, 112, 113, 114, 116, 117, 118, 119, 129, 130, 132, 134, 135, 137, 138, 139, 140, 142, 143, 144, 145, 146, 148, 151, 152, 153]

theorem transferred : RawEntry witness split 39886 frame ∧ Lift.Compatible 10 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 39886 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 39886 (Lift.period 10) = turns split :=
  Lift.order (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=39886) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (39886+i)) 892 (-2,2) :=
  Lift.carried (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=39886) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 154 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 39886 frame ∧
      Highway (fun i => orbit v (39886+i)) (Lift.period 10) (twice frame.unit) :=
  Completion.every (B:=154) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order038
