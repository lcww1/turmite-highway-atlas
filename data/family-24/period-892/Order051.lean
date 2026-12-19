import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder051 155 0xb00c00d00000000000100200300400500000100200300000000000000100000000100000000000100000000000100200000100200300400500600700000000000100200300000000100200300400500600700800900000100000000000100000000000100200300000000000000000000100000100000000000100200000100000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a 22 "" 16384 9279
#last_grid gridOrder051 runOrder051

namespace Order051
def rule := Lift.literal 154 [10, 22, 34, 46, 58, 69, 71, 74, 75, 76, 78, 80, 81, 82, 83, 84, 85, 89, 90, 91, 93, 94, 95, 97, 107, 108, 112, 113, 114, 122, 125, 126, 127, 129, 130, 131, 133, 134, 136, 137, 138, 139, 143, 149, 150, 151]
def split : Second.Split 10 := ⟨0,4,7,7,4,3,rfl,rfl,rfl⟩
def frame : Frame := ⟨(18,-12),.east⟩
def schedule := 0xb00c00d00000000000100200300400500000100200300000000000000100000000100000000000100000000000100200000100200300400500600700000000000100200300000000100200300400500600700800900000100000000000100000000000100200300000000000000000000100000100000000000100200000100000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a

theorem valid : Carrier.Law rule 155 schedule :=
  Lift.checked (k:=154) (rs:=[10, 22, 34, 46, 58, 69, 71, 74, 75, 76, 78, 80, 81, 82, 83, 84, 85, 89, 90, 91, 93, 94, 95, 97, 107, 108, 112, 113, 114, 122, 125, 126, 127, 129, 130, 131, 133, 134, 136, 137, 138, 139, 143, 149, 150, 151]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 10 rule :=
  Lift.compatible (k:=154) (rs:=[10, 22, 34, 46, 58, 69, 71, 74, 75, 76, 78, 80, 81, 82, 83, 84, 85, 89, 90, 91, 93, 94, 95, 97, 107, 108, 112, 113, 114, 122, 125, 126, 127, 129, 130, 131, 133, 134, 136, 137, 138, 139, 143, 149, 150, 151]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 155 schedule 9279 (start 22) gridOrder051 := runOrder051

theorem grid : Lift.gate 155 24 22 frame split 70884
    (Carrier.stop 155 schedule gridOrder051) = true := by decide +kernel

theorem entered : Lift.Entry rule 70884 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-18,-24,48,48⟩ 154 22 70884
    (Carrier.stop 155 schedule gridOrder051) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 70884 ≤ 154 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 70884 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 151 [10, 22, 34, 46, 58, 69, 71, 74, 75, 76, 78, 80, 81, 82, 83, 84, 85, 89, 90, 91, 93, 94, 95, 97, 107, 108, 112, 113, 114, 122, 125, 126, 127, 129, 130, 131, 133, 134, 136, 137, 138, 139, 143, 149, 150, 151]

theorem transferred : RawEntry witness split 70884 frame ∧ Lift.Compatible 10 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 70884 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 70884 (Lift.period 10) = turns split :=
  Lift.order (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=70884) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (70884+i)) 892 (2,-2) :=
  Lift.carried (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=70884) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 154 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 70884 frame ∧
      Highway (fun i => orbit v (70884+i)) (Lift.period 10) (twice frame.unit) :=
  Completion.every (B:=154) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order051
