import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder073 162 0xa00b00c00d00e00f00000100200000000000100200300000000000100200300400000000000100000000100200000000000100200300400000100200000100000100200300400000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600000000000100200300000000100000000100000000100000000100200300400000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009 22 "" 16384 6459
#last_grid gridOrder073 runOrder073

namespace Order073
def rule := Lift.literal 161 [9, 20, 31, 42, 53, 64, 69, 70, 72, 73, 75, 76, 78, 79, 83, 84, 85, 92, 103, 114, 119, 121, 124, 129, 130, 131, 134, 135, 137, 138, 139, 144, 145, 146, 150, 151, 152, 155]
def split : Second.Split 9 := ⟨0,7,3,6,0,6,rfl,rfl,rfl⟩
def frame : Frame := ⟨(21,6),.north⟩
def schedule := 0xa00b00c00d00e00f00000100200000000000100200300000000000100200300400000000000100000000100200000000000100200300400000100200000100000100200300400000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600000000000100200300000000100000000100000000100000000100200300400000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009

theorem valid : Carrier.Law rule 162 schedule :=
  Lift.checked (k:=161) (rs:=[9, 20, 31, 42, 53, 64, 69, 70, 72, 73, 75, 76, 78, 79, 83, 84, 85, 92, 103, 114, 119, 121, 124, 129, 130, 131, 134, 135, 137, 138, 139, 144, 145, 146, 150, 151, 152, 155]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 9 rule :=
  Lift.compatible (k:=161) (rs:=[9, 20, 31, 42, 53, 64, 69, 70, 72, 73, 75, 76, 78, 79, 83, 84, 85, 92, 103, 114, 119, 121, 124, 129, 130, 131, 134, 135, 137, 138, 139, 144, 145, 146, 150, 151, 152, 155]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 162 schedule 6459 (start 22) gridOrder073 := runOrder073

theorem grid : Lift.gate 162 26 22 frame split 54065
    (Carrier.stop 162 schedule gridOrder073) = true := by decide +kernel

theorem entered : Lift.Entry rule 54065 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-18,-19,43,40⟩ 161 22 54065
    (Carrier.stop 162 schedule gridOrder073) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 54065 ≤ 161 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 54065 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 155 [9, 20, 31, 42, 53, 64, 69, 70, 72, 73, 75, 76, 78, 79, 83, 84, 85, 92, 103, 114, 119, 121, 124, 129, 130, 131, 134, 135, 137, 138, 139, 144, 145, 146, 150, 151, 152, 155]

theorem transferred : RawEntry witness split 54065 frame ∧ Lift.Compatible 9 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 54065 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 54065 (Lift.period 9) = turns split :=
  Lift.order (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=54065) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (54065+i)) 812 (2,2) :=
  Lift.carried (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=54065) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 161 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 54065 frame ∧
      Highway (fun i => orbit v (54065+i)) (Lift.period 9) (twice frame.unit) :=
  Completion.every (B:=161) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order073
