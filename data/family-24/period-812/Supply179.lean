import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSupply179 178 0xa00000100000000100000100000000100000000100000000100200300000000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900000000100000100200300000000100200000100000000100000100000000100000000100000000100200300000000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009 27 "" 16384 9315
#last_grid gridSupply179 runSupply179

namespace Supply179
def rule := Lift.literal 177 [9, 20, 31, 42, 53, 63, 64, 68, 69, 71, 72, 74, 75, 77, 79, 80, 82, 85, 86, 90, 92, 93, 103, 114, 125, 136, 147, 157, 158, 162, 163, 165, 166, 168, 169, 171, 173, 174, 176]
def split : Second.Split 9 := ⟨4,6,0,2,1,9,rfl,rfl,rfl⟩
def frame : Frame := ⟨(5,20),.north⟩
def schedule := 0xa00000100000000100000100000000100000000100000000100200300000000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900000000100000100200300000000100200000100000000100000100000000100000000100000000100200300000000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009

theorem valid : Carrier.Law rule 178 schedule :=
  Lift.checked (k:=177) (rs:=[9, 20, 31, 42, 53, 63, 64, 68, 69, 71, 72, 74, 75, 77, 79, 80, 82, 85, 86, 90, 92, 93, 103, 114, 125, 136, 147, 157, 158, 162, 163, 165, 166, 168, 169, 171, 173, 174, 176]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 9 rule :=
  Lift.compatible (k:=177) (rs:=[9, 20, 31, 42, 53, 63, 64, 68, 69, 71, 72, 74, 75, 77, 79, 80, 82, 85, 86, 90, 92, 93, 103, 114, 125, 136, 147, 157, 158, 162, 163, 165, 166, 168, 169, 171, 173, 174, 176]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 178 schedule 9315 (start 27) gridSupply179 := runSupply179

theorem grid : Lift.gate 178 13 27 frame split 63873
    (Carrier.stop 178 schedule gridSupply179) = true := by decide +kernel

theorem entered : Lift.Entry rule 63873 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-23,-22,40,44⟩ 177 27 63873
    (Carrier.stop 178 schedule gridSupply179) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 63873 ≤ 177 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 63873 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 93 [9, 20, 31, 42, 53, 63, 64, 68, 69, 71, 72, 74, 75, 77, 79, 80, 82, 85, 86, 90, 92, 93]

theorem transferred : RawEntry witness split 63873 frame ∧ Lift.Compatible 9 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 63873 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 63873 (Lift.period 9) = turns split :=
  Lift.order (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=63873) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (63873+i)) 812 (2,2) :=
  Lift.carried (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=63873) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 177 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 63873 frame ∧
      Highway (fun i => orbit v (63873+i)) (Lift.period 9) (twice frame.unit) :=
  Completion.every (B:=177) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Supply179
