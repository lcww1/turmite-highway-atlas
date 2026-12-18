import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder223 156 0xa00b00c00000000000100200000000100200300000100000000100000100200300000100200300400500600700000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000000100000000000000100000100000100000100200300400500600000100000000000100000100000000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009 22 "" 16384 7862
#last_grid gridOrder223 runOrder223

namespace Order223
def rule := Lift.literal 155 [9, 20, 31, 42, 53, 64, 65, 67, 69, 70, 71, 73, 80, 82, 84, 86, 87, 88, 89, 91, 92, 103, 114, 125, 133, 137, 139, 140, 142, 146, 147, 150, 151, 152]
def split : Second.Split 9 := ⟨2,6,3,4,1,6,rfl,rfl,rfl⟩
def frame : Frame := ⟨(20,9),.north⟩
def schedule := 0xa00b00c00000000000100200000000100200300000100000000100000100200300000100200300400500600700000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000000100000000000000100000100000100000100200300400500600000100000000000100000100000000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009

theorem valid : Carrier.Law rule 156 schedule :=
  Lift.checked (k:=155) (rs:=[9, 20, 31, 42, 53, 64, 65, 67, 69, 70, 71, 73, 80, 82, 84, 86, 87, 88, 89, 91, 92, 103, 114, 125, 133, 137, 139, 140, 142, 146, 147, 150, 151, 152]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 9 rule :=
  Lift.compatible (k:=155) (rs:=[9, 20, 31, 42, 53, 64, 65, 67, 69, 70, 71, 73, 80, 82, 84, 86, 87, 88, 89, 91, 92, 103, 114, 125, 133, 137, 139, 140, 142, 146, 147, 150, 151, 152]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 156 schedule 7862 (start 22) gridOrder223 := runOrder223

theorem grid : Lift.gate 156 22 22 frame split 58291
    (Carrier.stop 156 schedule gridOrder223) = true := by decide +kernel

theorem entered : Lift.Entry rule 58291 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-18,-19,46,39⟩ 155 22 58291
    (Carrier.stop 156 schedule gridOrder223) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 58291 ≤ 155 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 58291 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 152 [9, 20, 31, 42, 53, 64, 65, 67, 69, 70, 71, 73, 80, 82, 84, 86, 87, 88, 89, 91, 92, 103, 114, 125, 133, 137, 139, 140, 142, 146, 147, 150, 151, 152]

theorem transferred : RawEntry witness split 58291 frame ∧ Lift.Compatible 9 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 58291 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 58291 (Lift.period 9) = turns split :=
  Lift.order (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=58291) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (58291+i)) 812 (2,2) :=
  Lift.carried (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=58291) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 155 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 58291 frame ∧
      Highway (fun i => orbit v (58291+i)) (Lift.period 9) (twice frame.unit) :=
  Completion.every (B:=155) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order223
