import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder032 111 0xa00b00c00d00e00f01000000000100000000000100200300000100200300400500600700800900a00000100200300400500000000000000100200000100200300400000100200000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009 14 "" 16384 1361
#last_grid gridOrder032 runOrder032

namespace Order032
def rule := Lift.literal 110 [9, 20, 31, 42, 53, 63, 66, 71, 74, 75, 76, 77, 83, 94, 98, 99, 100, 102, 103]
def split : Second.Split 9 := ⟨0,3,2,6,4,7,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-6,-11),.south⟩
def schedule := 0xa00b00c00d00e00f01000000000100000000000100200300000100200300400500600700800900a00000100200300400500000000000000100200000100200300400000100200000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009

theorem valid : Carrier.Law rule 111 schedule :=
  Lift.checked (k:=110) (rs:=[9, 20, 31, 42, 53, 63, 66, 71, 74, 75, 76, 77, 83, 94, 98, 99, 100, 102, 103]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 9 rule :=
  Lift.compatible (k:=110) (rs:=[9, 20, 31, 42, 53, 63, 66, 71, 74, 75, 76, 77, 83, 94, 98, 99, 100, 102, 103]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 111 schedule 1361 (start 14) gridOrder032 := runOrder032

theorem grid : Lift.gate 111 13 14 frame split 15267
    (Carrier.stop 111 schedule gridOrder032) = true := by decide +kernel

theorem entered : Lift.Entry rule 15267 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-10,-12,23,24⟩ 110 14 15267
    (Carrier.stop 111 schedule gridOrder032) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 15267 ≤ 110 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 15267 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 103 [9, 20, 31, 42, 53, 63, 66, 71, 74, 75, 76, 77, 83, 94, 98, 99, 100, 102, 103]

theorem transferred : RawEntry witness split 15267 frame ∧ Lift.Compatible 9 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 15267 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 15267 (Lift.period 9) = turns split :=
  Lift.order (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=15267) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (15267+i)) 812 (-2,-2) :=
  Lift.carried (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=15267) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 110 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 15267 frame ∧
      Highway (fun i => orbit v (15267+i)) (Lift.period 9) (twice frame.unit) :=
  Completion.every (B:=110) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order032
