import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder186 193 0xa00000100200300000100200300000100000000000000000000100200300400000100200000100200000000100000000100200300000100200300000000000100200300000100000100000000000100000000100000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900000100000100000100200300400000100000000100000000100200000100200000000000100200000000000100200300400500600700800900a00b00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009 35 "" 16384 7837
#last_grid gridOrder186 runOrder186

namespace Order186
def rule := Lift.literal 192 [9, 20, 31, 42, 53, 65, 66, 67, 70, 71, 72, 75, 78, 79, 81, 82, 84, 89, 91, 93, 103, 114, 125, 136, 138, 139, 141, 142, 143, 145, 147, 151, 152, 153, 157, 161, 162, 164, 165, 168, 171, 176, 177, 178, 179, 180, 181, 183, 187, 191]
def split : Second.Split 9 := ⟨4,5,3,2,2,6,rfl,rfl,rfl⟩
def frame : Frame := ⟨(9,22),.north⟩
def schedule := 0xa00000100200300000100200300000100000000000000000000100200300400000100200000100200000000100000000100200300000100200300000000000100200300000100000100000000000100000000100000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900000100000100000100200300400000100000000100000000100200000100200000000000100200000000000100200300400500600700800900a00b00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009

theorem valid : Carrier.Law rule 193 schedule :=
  Lift.checked (k:=192) (rs:=[9, 20, 31, 42, 53, 65, 66, 67, 70, 71, 72, 75, 78, 79, 81, 82, 84, 89, 91, 93, 103, 114, 125, 136, 138, 139, 141, 142, 143, 145, 147, 151, 152, 153, 157, 161, 162, 164, 165, 168, 171, 176, 177, 178, 179, 180, 181, 183, 187, 191]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 9 rule :=
  Lift.compatible (k:=192) (rs:=[9, 20, 31, 42, 53, 65, 66, 67, 70, 71, 72, 75, 78, 79, 81, 82, 84, 89, 91, 93, 103, 114, 125, 136, 138, 139, 141, 142, 143, 145, 147, 151, 152, 153, 157, 161, 162, 164, 165, 168, 171, 176, 177, 178, 179, 180, 181, 183, 187, 191]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 193 schedule 7837 (start 35) gridOrder186 := runOrder186

theorem grid : Lift.gate 193 13 35 frame split 54573
    (Carrier.stop 193 schedule gridOrder186) = true := by decide +kernel

theorem entered : Lift.Entry rule 54573 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-31,-15,44,39⟩ 192 35 54573
    (Carrier.stop 193 schedule gridOrder186) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 54573 ≤ 192 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 54573 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 191 [9, 20, 31, 42, 53, 65, 66, 67, 70, 71, 72, 75, 78, 79, 81, 82, 84, 89, 91, 93, 103, 114, 125, 136, 138, 139, 141, 142, 143, 145, 147, 151, 152, 153, 157, 161, 162, 164, 165, 168, 171, 176, 177, 178, 179, 180, 181, 183, 187, 191]

theorem transferred : RawEntry witness split 54573 frame ∧ Lift.Compatible 9 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 54573 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 54573 (Lift.period 9) = turns split :=
  Lift.order (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=54573) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (54573+i)) 812 (2,2) :=
  Lift.carried (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=54573) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 192 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 54573 frame ∧
      Highway (fun i => orbit v (54573+i)) (Lift.period 9) (twice frame.unit) :=
  Completion.every (B:=192) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order186
