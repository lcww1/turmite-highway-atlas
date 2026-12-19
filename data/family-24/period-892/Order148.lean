import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder148 138 0xb00000000000000000100000100000100000100000100200000000100000100200000000000000100000000100200000000100200300000100000100200300400500000100200000000100200000100000000000000000000000000100000100000100200000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a 18 "" 16384 3211
#last_grid gridOrder148 runOrder148

namespace Order148
def rule := Lift.literal 137 [10, 22, 34, 46, 58, 69, 70, 73, 75, 77, 78, 79, 80, 81, 82, 83, 84, 86, 89, 90, 93, 99, 101, 105, 106, 109, 110, 112, 113, 114, 115, 118, 120, 121, 124, 126, 128, 130, 132, 133, 134, 135, 136]
def split : Second.Split 10 := ⟨6,4,5,1,4,5,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-13,13),.west⟩
def schedule := 0xb00000000000000000100000100000100000100000100200000000100000100200000000000000100000000100200000000100200300000100000100200300400500000100200000000100200000100000000000000000000000000100000100000100200000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a

theorem valid : Carrier.Law rule 138 schedule :=
  Lift.checked (k:=137) (rs:=[10, 22, 34, 46, 58, 69, 70, 73, 75, 77, 78, 79, 80, 81, 82, 83, 84, 86, 89, 90, 93, 99, 101, 105, 106, 109, 110, 112, 113, 114, 115, 118, 120, 121, 124, 126, 128, 130, 132, 133, 134, 135, 136]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 10 rule :=
  Lift.compatible (k:=137) (rs:=[10, 22, 34, 46, 58, 69, 70, 73, 75, 77, 78, 79, 80, 81, 82, 83, 84, 86, 89, 90, 93, 99, 101, 105, 106, 109, 110, 112, 113, 114, 115, 118, 120, 121, 124, 126, 128, 130, 132, 133, 134, 135, 136]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 138 schedule 3211 (start 18) gridOrder148 := runOrder148

theorem grid : Lift.gate 138 15 18 frame split 25090
    (Carrier.stop 138 schedule gridOrder148) = true := by decide +kernel

theorem entered : Lift.Entry rule 25090 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-14,-12,26,29⟩ 137 18 25090
    (Carrier.stop 138 schedule gridOrder148) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 25090 ≤ 137 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 25090 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 136 [10, 22, 34, 46, 58, 69, 70, 73, 75, 77, 78, 79, 80, 81, 82, 83, 84, 86, 89, 90, 93, 99, 101, 105, 106, 109, 110, 112, 113, 114, 115, 118, 120, 121, 124, 126, 128, 130, 132, 133, 134, 135, 136]

theorem transferred : RawEntry witness split 25090 frame ∧ Lift.Compatible 10 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 25090 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 25090 (Lift.period 10) = turns split :=
  Lift.order (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=25090) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (25090+i)) 892 (-2,2) :=
  Lift.carried (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=25090) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 137 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 25090 frame ∧
      Highway (fun i => orbit v (25090+i)) (Lift.period 10) (twice frame.unit) :=
  Completion.every (B:=137) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order148
