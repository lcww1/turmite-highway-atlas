import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder258 134 0xb00c00d00000000100000000000100000000000100200000000000000000100200300000000100200000000100200300000100000100200300400500000100200000000100200000100000000000000000000000000100000100000100200000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a 22 "" 16384 4677
#last_grid gridOrder258 runOrder258

namespace Order258
def rule := Lift.literal 133 [10, 22, 34, 46, 58, 69, 70, 73, 75, 77, 78, 79, 80, 81, 82, 83, 84, 86, 89, 90, 93, 99, 101, 105, 106, 109, 110, 114, 115, 116, 117, 118, 121, 122, 123, 125, 126, 127, 129, 130]
def split : Second.Split 10 := ⟨5,3,5,2,5,5,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-15,15),.west⟩
def schedule := 0xb00c00d00000000100000000000100000000000100200000000000000000100200300000000100200000000100200300000100000100200300400500000100200000000100200000100000000000000000000000000100000100000100200000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a

theorem valid : Carrier.Law rule 134 schedule :=
  Lift.checked (k:=133) (rs:=[10, 22, 34, 46, 58, 69, 70, 73, 75, 77, 78, 79, 80, 81, 82, 83, 84, 86, 89, 90, 93, 99, 101, 105, 106, 109, 110, 114, 115, 116, 117, 118, 121, 122, 123, 125, 126, 127, 129, 130]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 10 rule :=
  Lift.compatible (k:=133) (rs:=[10, 22, 34, 46, 58, 69, 70, 73, 75, 77, 78, 79, 80, 81, 82, 83, 84, 86, 89, 90, 93, 99, 101, 105, 106, 109, 110, 114, 115, 116, 117, 118, 121, 122, 123, 125, 126, 127, 129, 130]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 134 schedule 4677 (start 22) gridOrder258 := runOrder258

theorem grid : Lift.gate 134 15 22 frame split 36602
    (Carrier.stop 134 schedule gridOrder258) = true := by decide +kernel

theorem entered : Lift.Entry rule 36602 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-18,-16,32,35⟩ 133 22 36602
    (Carrier.stop 134 schedule gridOrder258) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 36602 ≤ 133 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 36602 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 130 [10, 22, 34, 46, 58, 69, 70, 73, 75, 77, 78, 79, 80, 81, 82, 83, 84, 86, 89, 90, 93, 99, 101, 105, 106, 109, 110, 114, 115, 116, 117, 118, 121, 122, 123, 125, 126, 127, 129, 130]

theorem transferred : RawEntry witness split 36602 frame ∧ Lift.Compatible 10 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 36602 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 36602 (Lift.period 10) = turns split :=
  Lift.order (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=36602) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (36602+i)) 892 (-2,2) :=
  Lift.carried (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=36602) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 133 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 36602 frame ∧
      Highway (fun i => orbit v (36602+i)) (Lift.period 10) (twice frame.unit) :=
  Completion.every (B:=133) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order258
