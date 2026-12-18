import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder179 110 0xa00b00c00000000000100000000000000100200000100000000100200000100200000100000000100200300000000100000000100200300400500600700000000100000000000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009 11 "" 16384 1725
#last_grid gridOrder179 runOrder179

namespace Order179
def rule := Lift.literal 109 [9, 20, 31, 42, 53, 63, 64, 65, 67, 68, 76, 77, 79, 80, 84, 85, 87, 90, 93, 94, 96, 99, 100, 101, 102, 104, 105, 106]
def split : Second.Split 9 := ⟨2,1,9,4,6,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-2,-19),.south⟩
def schedule := 0xa00b00c00000000000100000000000000100200000100000000100200000100200000100000000100200300000000100000000100200300400500600700000000100000000000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009

theorem valid : Carrier.Law rule 110 schedule :=
  Lift.checked (k:=109) (rs:=[9, 20, 31, 42, 53, 63, 64, 65, 67, 68, 76, 77, 79, 80, 84, 85, 87, 90, 93, 94, 96, 99, 100, 101, 102, 104, 105, 106]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 9 rule :=
  Lift.compatible (k:=109) (rs:=[9, 20, 31, 42, 53, 63, 64, 65, 67, 68, 76, 77, 79, 80, 84, 85, 87, 90, 93, 94, 96, 99, 100, 101, 102, 104, 105, 106]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 110 schedule 1725 (start 11) gridOrder179 := runOrder179

theorem grid : Lift.gate 110 13 11 frame split 16367
    (Carrier.stop 110 schedule gridOrder179) = true := by decide +kernel

theorem entered : Lift.Entry rule 16367 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-7,-20,22,32⟩ 109 11 16367
    (Carrier.stop 110 schedule gridOrder179) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 16367 ≤ 109 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 16367 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 106 [9, 20, 31, 42, 53, 63, 64, 65, 67, 68, 76, 77, 79, 80, 84, 85, 87, 90, 93, 94, 96, 99, 100, 101, 102, 104, 105, 106]

theorem transferred : RawEntry witness split 16367 frame ∧ Lift.Compatible 9 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 16367 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 16367 (Lift.period 9) = turns split :=
  Lift.order (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=16367) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (16367+i)) 812 (-2,-2) :=
  Lift.carried (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=16367) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 109 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 16367 frame ∧
      Highway (fun i => orbit v (16367+i)) (Lift.period 9) (twice frame.unit) :=
  Completion.every (B:=109) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order179
