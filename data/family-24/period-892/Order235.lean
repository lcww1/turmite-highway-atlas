import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder235 170 0xb00000000100000000000000100000100200300400000000100000000100000100200300000000000100000100000000100200000100000000000100200000000100200300400500000000100000100200300000100200300400500600700000000000000100200300400000000100000100000000100200000100200000000000000100200000000100200300400500000100000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a 24 "" 16384 6037
#last_grid gridOrder235 runOrder235

namespace Order235
def rule := Lift.literal 169 [10, 22, 34, 46, 58, 69, 70, 71, 73, 79, 80, 83, 84, 85, 86, 89, 92, 93, 95, 97, 98, 103, 104, 105, 106, 114, 118, 120, 121, 127, 128, 131, 132, 133, 135, 138, 139, 141, 143, 144, 145, 149, 151, 152, 154, 155, 160, 162, 163, 164, 165, 167, 168]
def split : Second.Split 10 := ⟨2,3,4,5,5,6,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-4,-15),.south⟩
def schedule := 0xb00000000100000000000000100000100200300400000000100000000100000100200300000000000100000100000000100200000100000000000100200000000100200300400500000000100000100200300000100200300400500600700000000000000100200300400000000100000100000000100200000100200000000000000100200000000100200300400500000100000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a

theorem valid : Carrier.Law rule 170 schedule :=
  Lift.checked (k:=169) (rs:=[10, 22, 34, 46, 58, 69, 70, 71, 73, 79, 80, 83, 84, 85, 86, 89, 92, 93, 95, 97, 98, 103, 104, 105, 106, 114, 118, 120, 121, 127, 128, 131, 132, 133, 135, 138, 139, 141, 143, 144, 145, 149, 151, 152, 154, 155, 160, 162, 163, 164, 165, 167, 168]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 10 rule :=
  Lift.compatible (k:=169) (rs:=[10, 22, 34, 46, 58, 69, 70, 71, 73, 79, 80, 83, 84, 85, 86, 89, 92, 93, 95, 97, 98, 103, 104, 105, 106, 114, 118, 120, 121, 127, 128, 131, 132, 133, 135, 138, 139, 141, 143, 144, 145, 149, 151, 152, 154, 155, 160, 162, 163, 164, 165, 167, 168]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 170 schedule 6037 (start 24) gridOrder235 := runOrder235

theorem grid : Lift.gate 170 13 24 frame split 48379
    (Carrier.stop 170 schedule gridOrder235) = true := by decide +kernel

theorem entered : Lift.Entry rule 48379 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-20,-16,44,39⟩ 169 24 48379
    (Carrier.stop 170 schedule gridOrder235) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 48379 ≤ 169 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 48379 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 168 [10, 22, 34, 46, 58, 69, 70, 71, 73, 79, 80, 83, 84, 85, 86, 89, 92, 93, 95, 97, 98, 103, 104, 105, 106, 114, 118, 120, 121, 127, 128, 131, 132, 133, 135, 138, 139, 141, 143, 144, 145, 149, 151, 152, 154, 155, 160, 162, 163, 164, 165, 167, 168]

theorem transferred : RawEntry witness split 48379 frame ∧ Lift.Compatible 10 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 48379 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 48379 (Lift.period 10) = turns split :=
  Lift.order (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=48379) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (48379+i)) 892 (-2,-2) :=
  Lift.carried (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=48379) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 169 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 48379 frame ∧
      Highway (fun i => orbit v (48379+i)) (Lift.period 10) (twice frame.unit) :=
  Completion.every (B:=169) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order235
