import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder101 118 0xa00000000000100000000000100000000100200300000100000000100000100000100000000100200300400500000000000000100200300400000100200000100200300000000100200300000000000000000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009 12 "" 16384 2488
#last_grid gridOrder101 runOrder101

namespace Order101
def rule := Lift.literal 117 [9, 20, 31, 42, 53, 63, 64, 65, 66, 67, 71, 72, 76, 79, 84, 85, 86, 87, 93, 94, 96, 98, 100, 101, 103, 107, 108, 110, 111, 112, 114, 115, 116]
def split : Second.Split 9 := ⟨1,2,1,5,5,8,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-5,-22),.south⟩
def schedule := 0xa00000000000100000000000100000000100200300000100000000100000100000100000000100200300400500000000000000100200300400000100200000100200300000000100200300000000000000000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009

theorem valid : Carrier.Law rule 118 schedule :=
  Lift.checked (k:=117) (rs:=[9, 20, 31, 42, 53, 63, 64, 65, 66, 67, 71, 72, 76, 79, 84, 85, 86, 87, 93, 94, 96, 98, 100, 101, 103, 107, 108, 110, 111, 112, 114, 115, 116]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 9 rule :=
  Lift.compatible (k:=117) (rs:=[9, 20, 31, 42, 53, 63, 64, 65, 66, 67, 71, 72, 76, 79, 84, 85, 86, 87, 93, 94, 96, 98, 100, 101, 103, 107, 108, 110, 111, 112, 114, 115, 116]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 118 schedule 2488 (start 12) gridOrder101 := runOrder101

theorem grid : Lift.gate 118 13 12 frame split 21529
    (Carrier.stop 118 schedule gridOrder101) = true := by decide +kernel

theorem entered : Lift.Entry rule 21529 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-8,-23,26,31⟩ 117 12 21529
    (Carrier.stop 118 schedule gridOrder101) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 21529 ≤ 117 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 21529 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 116 [9, 20, 31, 42, 53, 63, 64, 65, 66, 67, 71, 72, 76, 79, 84, 85, 86, 87, 93, 94, 96, 98, 100, 101, 103, 107, 108, 110, 111, 112, 114, 115, 116]

theorem transferred : RawEntry witness split 21529 frame ∧ Lift.Compatible 9 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 21529 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 21529 (Lift.period 9) = turns split :=
  Lift.order (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=21529) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (21529+i)) 812 (-2,-2) :=
  Lift.carried (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=21529) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 117 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 21529 frame ∧
      Highway (fun i => orbit v (21529+i)) (Lift.period 9) (twice frame.unit) :=
  Completion.every (B:=117) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order101
