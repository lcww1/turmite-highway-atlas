import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder146 179 0xa00000100000100200000100200000000000000000100200300000100000100200000100200000100000100200300400000100000100200000100200300400000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900000100000100000100200300400000100000000100000000100200000100200000000000100200000000000100200300400500600700800900a00b00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009 29 "" 16384 6699
#last_grid gridOrder146 runOrder146

namespace Order146
def rule := Lift.literal 178 [9, 20, 31, 42, 53, 65, 66, 67, 70, 71, 72, 75, 78, 79, 81, 82, 84, 89, 91, 93, 103, 114, 125, 136, 141, 144, 146, 151, 153, 156, 159, 161, 165, 166, 167, 168, 169, 172, 175, 177]
def split : Second.Split 9 := ⟨5,1,3,1,6,6,rfl,rfl,rfl⟩
def frame : Frame := ⟨(9,22),.north⟩
def schedule := 0xa00000100000100200000100200000000000000000100200300000100000100200000100200000100000100200300400000100000100200000100200300400000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900000100000100000100200300400000100000000100000000100200000100200000000000100200000000000100200300400500600700800900a00b00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009

theorem valid : Carrier.Law rule 179 schedule :=
  Lift.checked (k:=178) (rs:=[9, 20, 31, 42, 53, 65, 66, 67, 70, 71, 72, 75, 78, 79, 81, 82, 84, 89, 91, 93, 103, 114, 125, 136, 141, 144, 146, 151, 153, 156, 159, 161, 165, 166, 167, 168, 169, 172, 175, 177]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 9 rule :=
  Lift.compatible (k:=178) (rs:=[9, 20, 31, 42, 53, 65, 66, 67, 70, 71, 72, 75, 78, 79, 81, 82, 84, 89, 91, 93, 103, 114, 125, 136, 141, 144, 146, 151, 153, 156, 159, 161, 165, 166, 167, 168, 169, 172, 175, 177]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 179 schedule 6699 (start 29) gridOrder146 := runOrder146

theorem grid : Lift.gate 179 13 29 frame split 50961
    (Carrier.stop 179 schedule gridOrder146) = true := by decide +kernel

theorem entered : Lift.Entry rule 50961 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-25,-15,40,39⟩ 178 29 50961
    (Carrier.stop 179 schedule gridOrder146) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 50961 ≤ 178 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 50961 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 177 [9, 20, 31, 42, 53, 65, 66, 67, 70, 71, 72, 75, 78, 79, 81, 82, 84, 89, 91, 93, 103, 114, 125, 136, 141, 144, 146, 151, 153, 156, 159, 161, 165, 166, 167, 168, 169, 172, 175, 177]

theorem transferred : RawEntry witness split 50961 frame ∧ Lift.Compatible 9 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 50961 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 50961 (Lift.period 9) = turns split :=
  Lift.order (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=50961) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (50961+i)) 812 (2,2) :=
  Lift.carried (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=50961) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 178 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 50961 frame ∧
      Highway (fun i => orbit v (50961+i)) (Lift.period 9) (twice frame.unit) :=
  Completion.every (B:=178) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order146
