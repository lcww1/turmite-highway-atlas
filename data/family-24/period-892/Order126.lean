import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder126 130 0xb00c00000000100000100200000100200300000000100000000000100000000100200000000100200300000100000100200300400500000100200000000100200000100000000000000000000000000100000100000100200000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a 18 "" 16384 3145
#last_grid gridOrder126 runOrder126

namespace Order126
def rule := Lift.literal 129 [10, 22, 34, 46, 58, 69, 70, 73, 75, 77, 78, 79, 80, 81, 82, 83, 84, 86, 89, 90, 93, 99, 101, 105, 106, 109, 110, 112, 113, 114, 116, 117, 121, 124, 126, 127]
def split : Second.Split 10 := ⟨6,6,5,1,2,5,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-13,13),.west⟩
def schedule := 0xb00c00000000100000100200000100200300000000100000000000100000000100200000000100200300000100000100200300400500000100200000000100200000100000000000000000000000000100000100000100200000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a

theorem valid : Carrier.Law rule 130 schedule :=
  Lift.checked (k:=129) (rs:=[10, 22, 34, 46, 58, 69, 70, 73, 75, 77, 78, 79, 80, 81, 82, 83, 84, 86, 89, 90, 93, 99, 101, 105, 106, 109, 110, 112, 113, 114, 116, 117, 121, 124, 126, 127]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 10 rule :=
  Lift.compatible (k:=129) (rs:=[10, 22, 34, 46, 58, 69, 70, 73, 75, 77, 78, 79, 80, 81, 82, 83, 84, 86, 89, 90, 93, 99, 101, 105, 106, 109, 110, 112, 113, 114, 116, 117, 121, 124, 126, 127]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 130 schedule 3145 (start 18) gridOrder126 := runOrder126

theorem grid : Lift.gate 130 15 18 frame split 25574
    (Carrier.stop 130 schedule gridOrder126) = true := by decide +kernel

theorem entered : Lift.Entry rule 25574 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-14,-12,26,29⟩ 129 18 25574
    (Carrier.stop 130 schedule gridOrder126) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 25574 ≤ 129 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 25574 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 127 [10, 22, 34, 46, 58, 69, 70, 73, 75, 77, 78, 79, 80, 81, 82, 83, 84, 86, 89, 90, 93, 99, 101, 105, 106, 109, 110, 112, 113, 114, 116, 117, 121, 124, 126, 127]

theorem transferred : RawEntry witness split 25574 frame ∧ Lift.Compatible 10 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 25574 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 25574 (Lift.period 10) = turns split :=
  Lift.order (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=25574) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (25574+i)) 892 (-2,2) :=
  Lift.carried (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=25574) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 129 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 25574 frame ∧
      Highway (fun i => orbit v (25574+i)) (Lift.period 10) (twice frame.unit) :=
  Completion.every (B:=129) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order126
