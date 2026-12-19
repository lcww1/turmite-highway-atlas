import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder203 177 0xb00000000000100000100000100200000000000100000100200000000100200000100000000100200300400500000100000000100200300400500600700800900a00b00000000100200000000000000100000100200000000100200000000000000000100200000100000000100200000100200000100200300400500000100200000000100200000100000000000000000000000000100000100000100200000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a 22 "" 16384 8157
#last_grid gridOrder203 runOrder203

namespace Order203
def rule := Lift.literal 176 [10, 22, 34, 46, 58, 69, 70, 73, 75, 77, 78, 79, 80, 81, 82, 83, 84, 86, 89, 90, 93, 99, 102, 105, 106, 108, 111, 112, 113, 114, 115, 118, 119, 122, 124, 125, 126, 127, 130, 131, 143, 144, 146, 152, 153, 155, 158, 159, 162, 164, 165, 166, 169, 171, 173, 174, 175]
def split : Second.Split 10 := ⟨5,8,5,2,0,5,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-15,15),.west⟩
def schedule := 0xb00000000000100000100000100200000000000100000100200000000100200000100000000100200300400500000100000000100200300400500600700800900a00b00000000100200000000000000100000100200000000100200000000000000000100200000100000000100200000100200000100200300400500000100200000000100200000100000000000000000000000000100000100000100200000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a

theorem valid : Carrier.Law rule 177 schedule :=
  Lift.checked (k:=176) (rs:=[10, 22, 34, 46, 58, 69, 70, 73, 75, 77, 78, 79, 80, 81, 82, 83, 84, 86, 89, 90, 93, 99, 102, 105, 106, 108, 111, 112, 113, 114, 115, 118, 119, 122, 124, 125, 126, 127, 130, 131, 143, 144, 146, 152, 153, 155, 158, 159, 162, 164, 165, 166, 169, 171, 173, 174, 175]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 10 rule :=
  Lift.compatible (k:=176) (rs:=[10, 22, 34, 46, 58, 69, 70, 73, 75, 77, 78, 79, 80, 81, 82, 83, 84, 86, 89, 90, 93, 99, 102, 105, 106, 108, 111, 112, 113, 114, 115, 118, 119, 122, 124, 125, 126, 127, 130, 131, 143, 144, 146, 152, 153, 155, 158, 159, 162, 164, 165, 166, 169, 171, 173, 174, 175]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 177 schedule 8157 (start 22) gridOrder203 := runOrder203

theorem grid : Lift.gate 177 15 22 frame split 51826
    (Carrier.stop 177 schedule gridOrder203) = true := by decide +kernel

theorem entered : Lift.Entry rule 51826 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-18,-21,36,40⟩ 176 22 51826
    (Carrier.stop 177 schedule gridOrder203) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 51826 ≤ 176 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 51826 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 175 [10, 22, 34, 46, 58, 69, 70, 73, 75, 77, 78, 79, 80, 81, 82, 83, 84, 86, 89, 90, 93, 99, 102, 105, 106, 108, 111, 112, 113, 114, 115, 118, 119, 122, 124, 125, 126, 127, 130, 131, 143, 144, 146, 152, 153, 155, 158, 159, 162, 164, 165, 166, 169, 171, 173, 174, 175]

theorem transferred : RawEntry witness split 51826 frame ∧ Lift.Compatible 10 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 51826 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 51826 (Lift.period 10) = turns split :=
  Lift.order (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=51826) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (51826+i)) 892 (-2,2) :=
  Lift.carried (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=51826) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 176 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 51826 frame ∧
      Highway (fun i => orbit v (51826+i)) (Lift.period 10) (twice frame.unit) :=
  Completion.every (B:=176) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order203
