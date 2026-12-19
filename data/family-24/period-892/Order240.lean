import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder240 171 0xb00000100000000000100000100200000100200300000100000000000000100200000100200300400500600700000000000000100200000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00000100200300400500000000000100000100200000000000000000000100000100200300400000000100000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a 12 "" 16384 2028
#last_grid gridOrder240 runOrder240

namespace Order240
def rule := Lift.literal 170 [10, 22, 34, 46, 58, 69, 70, 71, 73, 74, 79, 81, 82, 83, 84, 85, 86, 89, 91, 92, 93, 99, 110, 122, 134, 137, 138, 139, 140, 148, 151, 152, 153, 154, 156, 160, 163, 165, 166, 167, 169]
def split : Second.Split 10 := ⟨5,5,1,2,3,9,rfl,rfl,rfl⟩
def frame : Frame := ⟨(19,-7),.east⟩
def schedule := 0xb00000100000000000100000100200000100200300000100000000000000100200000100200300400500600700000000000000100200000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00000100200300400500000000000100000100200000000000000000000100000100200300400000000100000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a

theorem valid : Carrier.Law rule 171 schedule :=
  Lift.checked (k:=170) (rs:=[10, 22, 34, 46, 58, 69, 70, 71, 73, 74, 79, 81, 82, 83, 84, 85, 86, 89, 91, 92, 93, 99, 110, 122, 134, 137, 138, 139, 140, 148, 151, 152, 153, 154, 156, 160, 163, 165, 166, 167, 169]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 10 rule :=
  Lift.compatible (k:=170) (rs:=[10, 22, 34, 46, 58, 69, 70, 71, 73, 74, 79, 81, 82, 83, 84, 85, 86, 89, 91, 92, 93, 99, 110, 122, 134, 137, 138, 139, 140, 148, 151, 152, 153, 154, 156, 160, 163, 165, 166, 167, 169]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 171 schedule 2028 (start 12) gridOrder240 := runOrder240

theorem grid : Lift.gate 171 18 12 frame split 21162
    (Carrier.stop 171 schedule gridOrder240) = true := by decide +kernel

theorem entered : Lift.Entry rule 21162 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-8,-13,29,28⟩ 170 12 21162
    (Carrier.stop 171 schedule gridOrder240) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 21162 ≤ 170 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 21162 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 169 [10, 22, 34, 46, 58, 69, 70, 71, 73, 74, 79, 81, 82, 83, 84, 85, 86, 89, 91, 92, 93, 99, 110, 122, 134, 137, 138, 139, 140, 148, 151, 152, 153, 154, 156, 160, 163, 165, 166, 167, 169]

theorem transferred : RawEntry witness split 21162 frame ∧ Lift.Compatible 10 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 21162 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 21162 (Lift.period 10) = turns split :=
  Lift.order (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=21162) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (21162+i)) 892 (2,-2) :=
  Lift.carried (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=21162) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 170 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 21162 frame ∧
      Highway (fun i => orbit v (21162+i)) (Lift.period 10) (twice frame.unit) :=
  Completion.every (B:=170) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order240
