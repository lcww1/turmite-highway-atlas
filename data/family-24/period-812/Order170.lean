import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder170 93 0xa00000100000100000100200300000100000100200000000000100200300400000000100200300000100000000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009 11 "" 16384 1047
#last_grid gridOrder170 runOrder170

namespace Order170
def rule := Lift.literal 92 [9, 20, 31, 42, 53, 63, 64, 66, 70, 71, 76, 77, 78, 81, 83, 87, 89, 91]
def split : Second.Split 9 := ⟨4,6,9,2,1,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(0,-17),.south⟩
def schedule := 0xa00000100000100000100200300000100000100200000000000100200300400000000100200300000100000000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009

theorem valid : Carrier.Law rule 93 schedule :=
  Lift.checked (k:=92) (rs:=[9, 20, 31, 42, 53, 63, 64, 66, 70, 71, 76, 77, 78, 81, 83, 87, 89, 91]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 9 rule :=
  Lift.compatible (k:=92) (rs:=[9, 20, 31, 42, 53, 63, 64, 66, 70, 71, 76, 77, 78, 81, 83, 87, 89, 91]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 93 schedule 1047 (start 11) gridOrder170 := runOrder170

theorem grid : Lift.gate 93 13 11 frame split 11911
    (Carrier.stop 93 schedule gridOrder170) = true := by decide +kernel

theorem entered : Lift.Entry rule 11911 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-7,-18,25,24⟩ 92 11 11911
    (Carrier.stop 93 schedule gridOrder170) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 11911 ≤ 92 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 11911 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 91 [9, 20, 31, 42, 53, 63, 64, 66, 70, 71, 76, 77, 78, 81, 83, 87, 89, 91]

theorem transferred : RawEntry witness split 11911 frame ∧ Lift.Compatible 9 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 11911 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 11911 (Lift.period 9) = turns split :=
  Lift.order (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=11911) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (11911+i)) 812 (-2,-2) :=
  Lift.carried (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=11911) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 92 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 11911 frame ∧
      Highway (fun i => orbit v (11911+i)) (Lift.period 9) (twice frame.unit) :=
  Completion.every (B:=92) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order170
