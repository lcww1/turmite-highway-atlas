import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder209 113 0xa00b00c00d00e00f01001101200000100200300400500600700800900000000000000000100200300400500600700000000100200000100000100000000100200300400500000100000000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009 15 "" 16384 1671
#last_grid gridOrder209 runOrder209

namespace Order209
def rule := Lift.literal 112 [9, 20, 31, 42, 53, 63, 64, 66, 72, 73, 75, 77, 80, 81, 89, 90, 91, 92, 93, 103]
def split : Second.Split 9 := ⟨2,4,9,4,3,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(0,-17),.south⟩
def schedule := 0xa00b00c00d00e00f01001101200000100200300400500600700800900000000000000000100200300400500600700000000100200000100000100000000100200300400500000100000000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009

theorem valid : Carrier.Law rule 113 schedule :=
  Lift.checked (k:=112) (rs:=[9, 20, 31, 42, 53, 63, 64, 66, 72, 73, 75, 77, 80, 81, 89, 90, 91, 92, 93, 103]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 9 rule :=
  Lift.compatible (k:=112) (rs:=[9, 20, 31, 42, 53, 63, 64, 66, 72, 73, 75, 77, 80, 81, 89, 90, 91, 92, 93, 103]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 113 schedule 1671 (start 15) gridOrder209 := runOrder209

theorem grid : Lift.gate 113 13 15 frame split 15271
    (Carrier.stop 113 schedule gridOrder209) = true := by decide +kernel

theorem entered : Lift.Entry rule 15271 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-11,-18,27,27⟩ 112 15 15271
    (Carrier.stop 113 schedule gridOrder209) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 15271 ≤ 112 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 15271 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 93 [9, 20, 31, 42, 53, 63, 64, 66, 72, 73, 75, 77, 80, 81, 89, 90, 91, 92, 93]

theorem transferred : RawEntry witness split 15271 frame ∧ Lift.Compatible 9 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 15271 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 15271 (Lift.period 9) = turns split :=
  Lift.order (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=15271) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (15271+i)) 812 (-2,-2) :=
  Lift.carried (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=15271) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 112 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 15271 frame ∧
      Highway (fun i => orbit v (15271+i)) (Lift.period 9) (twice frame.unit) :=
  Completion.every (B:=112) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order209
