import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder259 152 0xb00000100000100000000000000100000100000100000100000100000100200000100000000000100200000000000000000000000000100000000100200000100200300400000100000000100000100200000100200300000000100200000100200000000000000100200000000100200300400500000100000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a 21 "" 16384 4749
#last_grid gridOrder259 runOrder259

namespace Order259
def rule := Lift.literal 151 [10, 22, 34, 46, 58, 69, 70, 71, 73, 79, 80, 83, 84, 85, 86, 89, 92, 93, 97, 100, 102, 103, 105, 110, 113, 114, 116, 117, 118, 119, 120, 121, 122, 123, 126, 127, 128, 130, 133, 135, 137, 139, 141, 143, 144, 145, 146, 148, 150]
def split : Second.Split 10 := ⟨5,3,4,2,5,6,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-4,-15),.south⟩
def schedule := 0xb00000100000100000000000000100000100000100000100000100000100200000100000000000100200000000000000000000000000100000000100200000100200300400000100000000100000100200000100200300000000100200000100200000000000000100200000000100200300400500000100000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a

theorem valid : Carrier.Law rule 152 schedule :=
  Lift.checked (k:=151) (rs:=[10, 22, 34, 46, 58, 69, 70, 71, 73, 79, 80, 83, 84, 85, 86, 89, 92, 93, 97, 100, 102, 103, 105, 110, 113, 114, 116, 117, 118, 119, 120, 121, 122, 123, 126, 127, 128, 130, 133, 135, 137, 139, 141, 143, 144, 145, 146, 148, 150]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 10 rule :=
  Lift.compatible (k:=151) (rs:=[10, 22, 34, 46, 58, 69, 70, 71, 73, 79, 80, 83, 84, 85, 86, 89, 92, 93, 97, 100, 102, 103, 105, 110, 113, 114, 116, 117, 118, 119, 120, 121, 122, 123, 126, 127, 128, 130, 133, 135, 137, 139, 141, 143, 144, 145, 146, 148, 150]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 152 schedule 4749 (start 21) gridOrder259 := runOrder259

theorem grid : Lift.gate 152 13 21 frame split 36583
    (Carrier.stop 152 schedule gridOrder259) = true := by decide +kernel

theorem entered : Lift.Entry rule 36583 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-17,-16,34,36⟩ 151 21 36583
    (Carrier.stop 152 schedule gridOrder259) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 36583 ≤ 151 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 36583 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 150 [10, 22, 34, 46, 58, 69, 70, 71, 73, 79, 80, 83, 84, 85, 86, 89, 92, 93, 97, 100, 102, 103, 105, 110, 113, 114, 116, 117, 118, 119, 120, 121, 122, 123, 126, 127, 128, 130, 133, 135, 137, 139, 141, 143, 144, 145, 146, 148, 150]

theorem transferred : RawEntry witness split 36583 frame ∧ Lift.Compatible 10 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 36583 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 36583 (Lift.period 10) = turns split :=
  Lift.order (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=36583) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (36583+i)) 892 (-2,-2) :=
  Lift.carried (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=36583) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 151 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 36583 frame ∧
      Highway (fun i => orbit v (36583+i)) (Lift.period 10) (twice frame.unit) :=
  Completion.every (B:=151) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order259
