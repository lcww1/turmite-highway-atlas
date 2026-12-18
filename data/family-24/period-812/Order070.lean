import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder070 101 0xa00b00c00d00e00f01000000100200300000100000000000100200000000100000100200000100200000000000000000000000100200000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009 21 "" 16384 2244
#last_grid gridOrder070 runOrder070

namespace Order070
def rule := Lift.literal 100 [9, 20, 31, 42, 53, 64, 67, 68, 69, 70, 71, 72, 73, 76, 79, 81, 82, 85, 86, 87, 89, 93]
def split : Second.Split 9 := ⟨0,7,0,6,0,9,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-16,12),.west⟩
def schedule := 0xa00b00c00d00e00f01000000100200300000100000000000100200000000100000100200000100200000000000000000000000100200000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009

theorem valid : Carrier.Law rule 101 schedule :=
  Lift.checked (k:=100) (rs:=[9, 20, 31, 42, 53, 64, 67, 68, 69, 70, 71, 72, 73, 76, 79, 81, 82, 85, 86, 87, 89, 93]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 9 rule :=
  Lift.compatible (k:=100) (rs:=[9, 20, 31, 42, 53, 64, 67, 68, 69, 70, 71, 72, 73, 76, 79, 81, 82, 85, 86, 87, 89, 93]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 101 schedule 2244 (start 21) gridOrder070 := runOrder070

theorem grid : Lift.gate 101 18 21 frame split 21784
    (Carrier.stop 101 schedule gridOrder070) = true := by decide +kernel

theorem entered : Lift.Entry rule 21784 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-17,-15,26,34⟩ 100 21 21784
    (Carrier.stop 101 schedule gridOrder070) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 21784 ≤ 100 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 21784 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 93 [9, 20, 31, 42, 53, 64, 67, 68, 69, 70, 71, 72, 73, 76, 79, 81, 82, 85, 86, 87, 89, 93]

theorem transferred : RawEntry witness split 21784 frame ∧ Lift.Compatible 9 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 21784 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 21784 (Lift.period 9) = turns split :=
  Lift.order (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=21784) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (21784+i)) 812 (-2,2) :=
  Lift.carried (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=21784) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 100 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 21784 frame ∧
      Highway (fun i => orbit v (21784+i)) (Lift.period 9) (twice frame.unit) :=
  Completion.every (B:=100) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order070
