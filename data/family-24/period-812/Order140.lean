import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder140 112 0xa00b00c00d00e00f01001100000100200300400500600700800900000000100000100000000000100000000000100000100200000100200000100200300000000000100000000000000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009 15 "" 16384 2606
#last_grid gridOrder140 runOrder140

namespace Order140
def rule := Lift.literal 111 [9, 20, 31, 42, 53, 63, 64, 65, 66, 68, 69, 70, 74, 77, 80, 82, 83, 84, 86, 87, 88, 90, 92, 93, 103]
def split : Second.Split 9 := ⟨1,6,0,5,1,9,rfl,rfl,rfl⟩
def frame : Frame := ⟨(16,5),.north⟩
def schedule := 0xa00b00c00d00e00f01001100000100200300400500600700800900000000100000100000000000100000000000100000100200000100200000100200300000000000100000000000000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009

theorem valid : Carrier.Law rule 112 schedule :=
  Lift.checked (k:=111) (rs:=[9, 20, 31, 42, 53, 63, 64, 65, 66, 68, 69, 70, 74, 77, 80, 82, 83, 84, 86, 87, 88, 90, 92, 93, 103]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 9 rule :=
  Lift.compatible (k:=111) (rs:=[9, 20, 31, 42, 53, 63, 64, 65, 66, 68, 69, 70, 74, 77, 80, 82, 83, 84, 86, 87, 88, 90, 92, 93, 103]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 112 schedule 2606 (start 15) gridOrder140 := runOrder140

theorem grid : Lift.gate 112 15 15 frame split 22139
    (Carrier.stop 112 schedule gridOrder140) = true := by decide +kernel

theorem entered : Lift.Entry rule 22139 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-11,-18,31,27⟩ 111 15 22139
    (Carrier.stop 112 schedule gridOrder140) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 22139 ≤ 111 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 22139 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 93 [9, 20, 31, 42, 53, 63, 64, 65, 66, 68, 69, 70, 74, 77, 80, 82, 83, 84, 86, 87, 88, 90, 92, 93]

theorem transferred : RawEntry witness split 22139 frame ∧ Lift.Compatible 9 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 22139 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 22139 (Lift.period 9) = turns split :=
  Lift.order (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=22139) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (22139+i)) 812 (2,2) :=
  Lift.carried (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=22139) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 111 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 22139 frame ∧
      Highway (fun i => orbit v (22139+i)) (Lift.period 9) (twice frame.unit) :=
  Completion.every (B:=111) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order140
