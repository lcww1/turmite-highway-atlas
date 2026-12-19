import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder142 143 0xb00000000000100000000100000000100200000000000000100200000000100200300400000000000100000000100000000100200300400000100200000100200300400000100000000000100000000000100200300000000000000000000100000100000000000100200000100000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a 21 "" 16384 7729
#last_grid gridOrder142 runOrder142

namespace Order142
def rule := Lift.literal 142 [10, 22, 34, 46, 58, 69, 71, 74, 75, 76, 78, 80, 81, 82, 83, 84, 85, 89, 90, 91, 93, 94, 95, 97, 102, 105, 110, 111, 113, 114, 116, 117, 118, 123, 124, 127, 128, 129, 130, 133, 134, 136, 137, 139, 140, 141]
def split : Second.Split 10 := ⟨6,5,0,1,3,10,rfl,rfl,rfl⟩
def frame : Frame := ⟨(18,-12),.east⟩
def schedule := 0xb00000000000100000000100000000100200000000000000100200000000100200300400000000000100000000100000000100200300400000100200000100200300400000100000000000100000000000100200300000000000000000000100000100000000000100200000100000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a

theorem valid : Carrier.Law rule 143 schedule :=
  Lift.checked (k:=142) (rs:=[10, 22, 34, 46, 58, 69, 71, 74, 75, 76, 78, 80, 81, 82, 83, 84, 85, 89, 90, 91, 93, 94, 95, 97, 102, 105, 110, 111, 113, 114, 116, 117, 118, 123, 124, 127, 128, 129, 130, 133, 134, 136, 137, 139, 140, 141]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 10 rule :=
  Lift.compatible (k:=142) (rs:=[10, 22, 34, 46, 58, 69, 71, 74, 75, 76, 78, 80, 81, 82, 83, 84, 85, 89, 90, 91, 93, 94, 95, 97, 102, 105, 110, 111, 113, 114, 116, 117, 118, 123, 124, 127, 128, 129, 130, 133, 134, 136, 137, 139, 140, 141]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 143 schedule 7729 (start 21) gridOrder142 := runOrder142

theorem grid : Lift.gate 143 19 21 frame split 60268
    (Carrier.stop 143 schedule gridOrder142) = true := by decide +kernel

theorem entered : Lift.Entry rule 60268 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-17,-19,41,44⟩ 142 21 60268
    (Carrier.stop 143 schedule gridOrder142) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 60268 ≤ 142 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 60268 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 141 [10, 22, 34, 46, 58, 69, 71, 74, 75, 76, 78, 80, 81, 82, 83, 84, 85, 89, 90, 91, 93, 94, 95, 97, 102, 105, 110, 111, 113, 114, 116, 117, 118, 123, 124, 127, 128, 129, 130, 133, 134, 136, 137, 139, 140, 141]

theorem transferred : RawEntry witness split 60268 frame ∧ Lift.Compatible 10 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 60268 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 60268 (Lift.period 10) = turns split :=
  Lift.order (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=60268) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (60268+i)) 892 (2,-2) :=
  Lift.carried (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=60268) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 142 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 60268 frame ∧
      Highway (fun i => orbit v (60268+i)) (Lift.period 10) (twice frame.unit) :=
  Completion.every (B:=142) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order142
