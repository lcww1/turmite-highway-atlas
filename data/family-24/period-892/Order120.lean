import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder120 133 0xb00c00d00e00f01001101201301400000100200300400500600700800900a00b00000100200300400500600700800900a00000100200000100000000100200300000100200000000000100000100000000100200000100200000000000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a 13 "" 16384 3883
#last_grid gridOrder120 runOrder120

namespace Order120
def rule := Lift.literal 132 [10, 22, 34, 46, 58, 69, 70, 71, 72, 73, 76, 79, 80, 82, 84, 85, 86, 89, 93, 94, 96, 99, 110, 122]
def split : Second.Split 10 := ⟨1,1,10,6,7,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(0,-17),.south⟩
def schedule := 0xb00c00d00e00f01001101201301400000100200300400500600700800900a00b00000100200300400500600700800900a00000100200000100000000100200300000100200000000000100000100000000100200000100200000000000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a

theorem valid : Carrier.Law rule 133 schedule :=
  Lift.checked (k:=132) (rs:=[10, 22, 34, 46, 58, 69, 70, 71, 72, 73, 76, 79, 80, 82, 84, 85, 86, 89, 93, 94, 96, 99, 110, 122]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 10 rule :=
  Lift.compatible (k:=132) (rs:=[10, 22, 34, 46, 58, 69, 70, 71, 72, 73, 76, 79, 80, 82, 84, 85, 86, 89, 93, 94, 96, 99, 110, 122]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 133 schedule 3883 (start 13) gridOrder120 := runOrder120

theorem grid : Lift.gate 133 13 13 frame split 36871
    (Carrier.stop 133 schedule gridOrder120) = true := by decide +kernel

theorem entered : Lift.Entry rule 36871 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-9,-18,37,35⟩ 132 13 36871
    (Carrier.stop 133 schedule gridOrder120) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 36871 ≤ 132 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 36871 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 99 [10, 22, 34, 46, 58, 69, 70, 71, 72, 73, 76, 79, 80, 82, 84, 85, 86, 89, 93, 94, 96, 99]

theorem transferred : RawEntry witness split 36871 frame ∧ Lift.Compatible 10 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 36871 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 36871 (Lift.period 10) = turns split :=
  Lift.order (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=36871) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (36871+i)) 892 (-2,-2) :=
  Lift.carried (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=36871) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 132 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 36871 frame ∧
      Highway (fun i => orbit v (36871+i)) (Lift.period 10) (twice frame.unit) :=
  Completion.every (B:=132) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order120
