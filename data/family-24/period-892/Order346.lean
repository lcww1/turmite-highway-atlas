import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder346 147 0xb00c00d00000000100000100200300000100200000000000100200000000100200000100200300400500600000000100200000000100000100200300000000000100000100000000100200300400500000100200000000100200000100000000000000000000000000100000100000100200000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a 21 "" 16384 4342
#last_grid gridOrder346 runOrder346

namespace Order346
def rule := Lift.literal 146 [10, 22, 34, 46, 58, 69, 70, 73, 75, 77, 78, 79, 80, 81, 82, 83, 84, 86, 89, 90, 93, 99, 100, 102, 104, 105, 106, 110, 112, 113, 116, 117, 124, 127, 128, 131, 132, 133, 136, 140, 142, 143]
def split : Second.Split 10 := ⟨3,4,5,4,4,5,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-16,16),.west⟩
def schedule := 0xb00c00d00000000100000100200300000100200000000000100200000000100200000100200300400500600000000100200000000100000100200300000000000100000100000000100200300400500000100200000000100200000100000000000000000000000000100000100000100200000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a

theorem valid : Carrier.Law rule 147 schedule :=
  Lift.checked (k:=146) (rs:=[10, 22, 34, 46, 58, 69, 70, 73, 75, 77, 78, 79, 80, 81, 82, 83, 84, 86, 89, 90, 93, 99, 100, 102, 104, 105, 106, 110, 112, 113, 116, 117, 124, 127, 128, 131, 132, 133, 136, 140, 142, 143]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 10 rule :=
  Lift.compatible (k:=146) (rs:=[10, 22, 34, 46, 58, 69, 70, 73, 75, 77, 78, 79, 80, 81, 82, 83, 84, 86, 89, 90, 93, 99, 100, 102, 104, 105, 106, 110, 112, 113, 116, 117, 124, 127, 128, 131, 132, 133, 136, 140, 142, 143]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 147 schedule 4342 (start 21) gridOrder346 := runOrder346

theorem grid : Lift.gate 147 15 21 frame split 33124
    (Carrier.stop 147 schedule gridOrder346) = true := by decide +kernel

theorem entered : Lift.Entry rule 33124 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-17,-13,32,33⟩ 146 21 33124
    (Carrier.stop 147 schedule gridOrder346) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 33124 ≤ 146 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 33124 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 143 [10, 22, 34, 46, 58, 69, 70, 73, 75, 77, 78, 79, 80, 81, 82, 83, 84, 86, 89, 90, 93, 99, 100, 102, 104, 105, 106, 110, 112, 113, 116, 117, 124, 127, 128, 131, 132, 133, 136, 140, 142, 143]

theorem transferred : RawEntry witness split 33124 frame ∧ Lift.Compatible 10 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 33124 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 33124 (Lift.period 10) = turns split :=
  Lift.order (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=33124) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (33124+i)) 892 (-2,2) :=
  Lift.carried (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=33124) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 146 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 33124 frame ∧
      Highway (fun i => orbit v (33124+i)) (Lift.period 10) (twice frame.unit) :=
  Completion.every (B:=146) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order346
