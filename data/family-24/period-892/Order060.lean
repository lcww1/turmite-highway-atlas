import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder060 158 0xb00000100200000100200000000000100200000100200000100200300000000000000000000000100200300000100200000100200000000000000000000000100000000100000100200300000100000000100200300400000100200300400500000100200000000100200000100000000000000000000000000100000100000100200000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a 22 "" 16384 7587
#last_grid gridOrder060 runOrder060

namespace Order060
def rule := Lift.literal 157 [10, 22, 34, 46, 58, 69, 70, 73, 75, 77, 78, 79, 80, 81, 82, 83, 84, 86, 89, 90, 93, 99, 104, 105, 107, 111, 113, 114, 116, 117, 118, 119, 120, 121, 122, 125, 128, 132, 133, 134, 135, 136, 137, 138, 142, 145, 148, 149, 150, 153, 156]
def split : Second.Split 10 := ⟨7,3,5,0,5,5,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-15,15),.west⟩
def schedule := 0xb00000100200000100200000000000100200000100200000100200300000000000000000000000100200300000100200000100200000000000000000000000100000000100000100200300000100000000100200300400000100200300400500000100200000000100200000100000000000000000000000000100000100000100200000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a

theorem valid : Carrier.Law rule 158 schedule :=
  Lift.checked (k:=157) (rs:=[10, 22, 34, 46, 58, 69, 70, 73, 75, 77, 78, 79, 80, 81, 82, 83, 84, 86, 89, 90, 93, 99, 104, 105, 107, 111, 113, 114, 116, 117, 118, 119, 120, 121, 122, 125, 128, 132, 133, 134, 135, 136, 137, 138, 142, 145, 148, 149, 150, 153, 156]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 10 rule :=
  Lift.compatible (k:=157) (rs:=[10, 22, 34, 46, 58, 69, 70, 73, 75, 77, 78, 79, 80, 81, 82, 83, 84, 86, 89, 90, 93, 99, 104, 105, 107, 111, 113, 114, 116, 117, 118, 119, 120, 121, 122, 125, 128, 132, 133, 134, 135, 136, 137, 138, 142, 145, 148, 149, 150, 153, 156]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 158 schedule 7587 (start 22) gridOrder060 := runOrder060

theorem grid : Lift.gate 158 15 22 frame split 50154
    (Carrier.stop 158 schedule gridOrder060) = true := by decide +kernel

theorem entered : Lift.Entry rule 50154 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-18,-17,35,36⟩ 157 22 50154
    (Carrier.stop 158 schedule gridOrder060) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 50154 ≤ 157 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 50154 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 156 [10, 22, 34, 46, 58, 69, 70, 73, 75, 77, 78, 79, 80, 81, 82, 83, 84, 86, 89, 90, 93, 99, 104, 105, 107, 111, 113, 114, 116, 117, 118, 119, 120, 121, 122, 125, 128, 132, 133, 134, 135, 136, 137, 138, 142, 145, 148, 149, 150, 153, 156]

theorem transferred : RawEntry witness split 50154 frame ∧ Lift.Compatible 10 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 50154 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 50154 (Lift.period 10) = turns split :=
  Lift.order (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=50154) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (50154+i)) 892 (-2,2) :=
  Lift.carried (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=50154) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 157 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 50154 frame ∧
      Highway (fun i => orbit v (50154+i)) (Lift.period 10) (twice frame.unit) :=
  Completion.every (B:=157) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order060
