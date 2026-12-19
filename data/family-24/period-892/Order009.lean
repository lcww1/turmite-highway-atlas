import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder009 138 0xb00c00d00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400000000100000100200300000000100200000000000000000100200300400000000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a 20 "" 16384 3583
#last_grid gridOrder009 runOrder009

namespace Order009
def rule := Lift.literal 137 [10, 22, 34, 46, 58, 69, 70, 71, 72, 77, 78, 79, 80, 81, 84, 85, 89, 91, 92, 97, 110, 122, 134]
def split : Second.Split 10 := ⟨7,8,1,0,0,9,rfl,rfl,rfl⟩
def frame : Frame := ⟨(13,16),.north⟩
def schedule := 0xb00c00d00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400000000100000100200300000000100200000000000000000100200300400000000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a

theorem valid : Carrier.Law rule 138 schedule :=
  Lift.checked (k:=137) (rs:=[10, 22, 34, 46, 58, 69, 70, 71, 72, 77, 78, 79, 80, 81, 84, 85, 89, 91, 92, 97, 110, 122, 134]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 10 rule :=
  Lift.compatible (k:=137) (rs:=[10, 22, 34, 46, 58, 69, 70, 71, 72, 77, 78, 79, 80, 81, 84, 85, 89, 91, 92, 97, 110, 122, 134]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 138 schedule 3583 (start 20) gridOrder009 := runOrder009

theorem grid : Lift.gate 138 13 20 frame split 31465
    (Carrier.stop 138 schedule gridOrder009) = true := by decide +kernel

theorem entered : Lift.Entry rule 31465 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-16,-16,33,34⟩ 137 20 31465
    (Carrier.stop 138 schedule gridOrder009) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 31465 ≤ 137 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 31465 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 99 [10, 22, 34, 46, 58, 69, 70, 71, 72, 77, 78, 79, 80, 81, 84, 85, 89, 91, 92, 97]

theorem transferred : RawEntry witness split 31465 frame ∧ Lift.Compatible 10 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 31465 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 31465 (Lift.period 10) = turns split :=
  Lift.order (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=31465) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (31465+i)) 892 (2,2) :=
  Lift.carried (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=31465) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 137 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 31465 frame ∧
      Highway (fun i => orbit v (31465+i)) (Lift.period 10) (twice frame.unit) :=
  Completion.every (B:=137) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order009
