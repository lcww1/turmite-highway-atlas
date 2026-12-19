import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder390 117 0xb00c00d00e00000000000000100200000000000100000000100000000100000100200000100200000000100200000100000000000000000000000000100000100000100200000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a 19 "" 16384 2792
#last_grid gridOrder390 runOrder390

namespace Order390
def rule := Lift.literal 116 [10, 22, 34, 46, 58, 69, 70, 73, 75, 77, 78, 79, 80, 81, 82, 83, 84, 86, 89, 90, 93, 96, 98, 99, 101, 102, 104, 105, 106, 109, 110, 111, 112]
def split : Second.Split 10 := ⟨3,8,5,4,0,5,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-14,14),.west⟩
def schedule := 0xb00c00d00e00000000000000100200000000000100000000100000000100000100200000100200000000100200000100000000000000000000000000100000100000100200000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a

theorem valid : Carrier.Law rule 117 schedule :=
  Lift.checked (k:=116) (rs:=[10, 22, 34, 46, 58, 69, 70, 73, 75, 77, 78, 79, 80, 81, 82, 83, 84, 86, 89, 90, 93, 96, 98, 99, 101, 102, 104, 105, 106, 109, 110, 111, 112]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 10 rule :=
  Lift.compatible (k:=116) (rs:=[10, 22, 34, 46, 58, 69, 70, 73, 75, 77, 78, 79, 80, 81, 82, 83, 84, 86, 89, 90, 93, 96, 98, 99, 101, 102, 104, 105, 106, 109, 110, 111, 112]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 117 schedule 2792 (start 19) gridOrder390 := runOrder390

theorem grid : Lift.gate 117 16 19 frame split 25272
    (Carrier.stop 117 schedule gridOrder390) = true := by decide +kernel

theorem entered : Lift.Entry rule 25272 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-15,-13,27,32⟩ 116 19 25272
    (Carrier.stop 117 schedule gridOrder390) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 25272 ≤ 116 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 25272 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 112 [10, 22, 34, 46, 58, 69, 70, 73, 75, 77, 78, 79, 80, 81, 82, 83, 84, 86, 89, 90, 93, 96, 98, 99, 101, 102, 104, 105, 106, 109, 110, 111, 112]

theorem transferred : RawEntry witness split 25272 frame ∧ Lift.Compatible 10 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 25272 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 25272 (Lift.period 10) = turns split :=
  Lift.order (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=25272) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (25272+i)) 892 (-2,2) :=
  Lift.carried (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=25272) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 116 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 25272 frame ∧
      Highway (fun i => orbit v (25272+i)) (Lift.period 10) (twice frame.unit) :=
  Completion.every (B:=116) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order390
