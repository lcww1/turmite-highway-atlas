import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder239 110 0xa00b00000000100000000100200300000100200300400500600000000100200000100200300000100000000000100000000000000100200300400500000000100200000000000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009 11 "" 16384 1429
#last_grid gridOrder239 runOrder239

namespace Order239
def rule := Lift.literal 109 [9, 20, 31, 42, 53, 63, 64, 65, 68, 69, 75, 76, 77, 78, 80, 81, 82, 84, 88, 91, 92, 99, 103, 104, 106, 107]
def split : Second.Split 9 := ⟨2,7,9,4,0,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(0,-17),.south⟩
def schedule := 0xa00b00000000100000000100200300000100200300400500600000000100200000100200300000100000000000100000000000000100200300400500000000100200000000000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009

theorem valid : Carrier.Law rule 110 schedule :=
  Lift.checked (k:=109) (rs:=[9, 20, 31, 42, 53, 63, 64, 65, 68, 69, 75, 76, 77, 78, 80, 81, 82, 84, 88, 91, 92, 99, 103, 104, 106, 107]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 9 rule :=
  Lift.compatible (k:=109) (rs:=[9, 20, 31, 42, 53, 63, 64, 65, 68, 69, 75, 76, 77, 78, 80, 81, 82, 84, 88, 91, 92, 99, 103, 104, 106, 107]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 110 schedule 1429 (start 11) gridOrder239 := runOrder239

theorem grid : Lift.gate 110 13 11 frame split 13143
    (Carrier.stop 110 schedule gridOrder239) = true := by decide +kernel

theorem entered : Lift.Entry rule 13143 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-7,-18,22,26⟩ 109 11 13143
    (Carrier.stop 110 schedule gridOrder239) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 13143 ≤ 109 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 13143 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 107 [9, 20, 31, 42, 53, 63, 64, 65, 68, 69, 75, 76, 77, 78, 80, 81, 82, 84, 88, 91, 92, 99, 103, 104, 106, 107]

theorem transferred : RawEntry witness split 13143 frame ∧ Lift.Compatible 9 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 13143 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 13143 (Lift.period 9) = turns split :=
  Lift.order (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=13143) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (13143+i)) 812 (-2,-2) :=
  Lift.carried (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=13143) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 109 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 13143 frame ∧
      Highway (fun i => orbit v (13143+i)) (Lift.period 9) (twice frame.unit) :=
  Completion.every (B:=109) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order239
