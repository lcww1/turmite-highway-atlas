import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder136 184 0xa00b00000100200000000000000000100000100000100200300000100200000000000000000100000000100200000100000100200300400000100000100200000100200300400000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900000100000100000100200300400000100000000100000000100200000100200000000000100200000000000100200300400500600700800900a00b00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009 31 "" 16384 7424
#last_grid gridOrder136 runOrder136

namespace Order136
def rule := Lift.literal 183 [9, 20, 31, 42, 53, 65, 66, 67, 70, 71, 72, 75, 78, 79, 81, 82, 84, 89, 91, 93, 103, 114, 125, 136, 141, 144, 146, 151, 153, 156, 157, 159, 160, 161, 162, 163, 166, 170, 172, 174, 175, 176, 177, 178, 181]
def split : Second.Split 9 := ⟨1,5,6,5,2,3,rfl,rfl,rfl⟩
def frame : Frame := ⟨(10,23),.north⟩
def schedule := 0xa00b00000100200000000000000000100000100000100200300000100200000000000000000100000000100200000100000100200300400000100000100200000100200300400000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900000100000100000100200300400000100000000100000000100200000100200000000000100200000000000100200300400500600700800900a00b00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009

theorem valid : Carrier.Law rule 184 schedule :=
  Lift.checked (k:=183) (rs:=[9, 20, 31, 42, 53, 65, 66, 67, 70, 71, 72, 75, 78, 79, 81, 82, 84, 89, 91, 93, 103, 114, 125, 136, 141, 144, 146, 151, 153, 156, 157, 159, 160, 161, 162, 163, 166, 170, 172, 174, 175, 176, 177, 178, 181]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 9 rule :=
  Lift.compatible (k:=183) (rs:=[9, 20, 31, 42, 53, 65, 66, 67, 70, 71, 72, 75, 78, 79, 81, 82, 84, 89, 91, 93, 103, 114, 125, 136, 141, 144, 146, 151, 153, 156, 157, 159, 160, 161, 162, 163, 166, 170, 172, 174, 175, 176, 177, 178, 181]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 184 schedule 7424 (start 31) gridOrder136 := runOrder136

theorem grid : Lift.gate 184 16 31 frame split 55275
    (Carrier.stop 184 schedule gridOrder136) = true := by decide +kernel

theorem entered : Lift.Entry rule 55275 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-27,-15,42,43⟩ 183 31 55275
    (Carrier.stop 184 schedule gridOrder136) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 55275 ≤ 183 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 55275 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 181 [9, 20, 31, 42, 53, 65, 66, 67, 70, 71, 72, 75, 78, 79, 81, 82, 84, 89, 91, 93, 103, 114, 125, 136, 141, 144, 146, 151, 153, 156, 157, 159, 160, 161, 162, 163, 166, 170, 172, 174, 175, 176, 177, 178, 181]

theorem transferred : RawEntry witness split 55275 frame ∧ Lift.Compatible 9 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 55275 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 55275 (Lift.period 9) = turns split :=
  Lift.order (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=55275) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (55275+i)) 812 (2,2) :=
  Lift.carried (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=55275) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 183 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 55275 frame ∧
      Highway (fun i => orbit v (55275+i)) (Lift.period 9) (twice frame.unit) :=
  Completion.every (B:=183) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order136
