import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef14x049 172 0xd00e00000000000000000000000100000100200300000000000000000000000100000100000100200300400500600000100000000100200000100200300400000000000100200300000000100200300400500600700800900000000000000100200300400500600700800900000000100000100000100200300400000100200000000100000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 20 "" 16384 5432
#last_grid gridRef14x049 runRef14x049

namespace Ref14x049
def rule := Lift.literal 171 [12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 89, 94, 96, 98, 99, 109, 110, 111, 112, 122, 123, 127, 128, 129, 134, 137, 138, 140, 147, 149, 151, 152, 153, 154, 155, 156, 157, 161, 163, 164, 165, 166, 167, 168, 169]
def split : Second.Split 12 := ⟨0,3,10,9,7,2,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-11,-12),.south⟩
def schedule := 0xd00e00000000000000000000000100000100200300000000000000000000000100000100000100200300400500600000100000000100200000100200300400000000000100200300000000100200300400500600700800900000000000000100200300400500600700800900000000100000100000100200300400000100200000000100000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 172 schedule :=
  Lift.checked (k:=171) (rs:=[12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 89, 94, 96, 98, 99, 109, 110, 111, 112, 122, 123, 127, 128, 129, 134, 137, 138, 140, 147, 149, 151, 152, 153, 154, 155, 156, 157, 161, 163, 164, 165, 166, 167, 168, 169]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=171) (rs:=[12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 89, 94, 96, 98, 99, 109, 110, 111, 112, 122, 123, 127, 128, 129, 134, 137, 138, 140, 147, 149, 151, 152, 153, 154, 155, 156, 157, 161, 163, 164, 165, 166, 167, 168, 169]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 172 schedule 5432 (start 20) gridRef14x049 := runRef14x049

theorem grid : Lift.gate 172 13 20 frame split 55641
    (Carrier.stop 172 schedule gridRef14x049) = true := by decide +kernel

theorem entered : Lift.Entry rule 55641 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-16,-13,42,34⟩ 171 20 55641
    (Carrier.stop 172 schedule gridRef14x049) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 55641 ≤ 171 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 55641 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 169 [12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 89, 94, 96, 98, 99, 109, 110, 111, 112, 122, 123, 127, 128, 129, 134, 137, 138, 140, 147, 149, 151, 152, 153, 154, 155, 156, 157, 161, 163, 164, 165, 166, 167, 168, 169]

theorem transferred : RawEntry witness split 55641 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 55641 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 55641 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=55641) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (55641+i)) 1052 (-2,-2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=55641) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 171 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 55641 frame ∧
      Highway (fun i => orbit v (55641+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=171) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref14x049
