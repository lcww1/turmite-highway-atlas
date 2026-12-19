import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef14x415 169 0xd00000000100200000100200300400000000100000000000100000000100200000000100000000100200300000000000100000100000000100000000100000100200300000000100000100000000100200300000000100200000000100200300400500600700000000000100200000100200300000000100200300400500600000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 20 "" 16384 8309
#last_grid gridRef14x415 runRef14x415

namespace Ref14x415
def rule := Lift.literal 168 [12, 26, 40, 54, 68, 81, 82, 83, 90, 91, 95, 98, 99, 100, 108, 109, 112, 113, 117, 118, 120, 122, 123, 127, 129, 130, 132, 133, 135, 137, 138, 139, 143, 144, 146, 147, 150, 151, 153, 154, 155, 157, 158, 163, 166, 167]
def split : Second.Split 12 := ⟨2,9,12,7,1,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(34,-28),.east⟩
def schedule := 0xd00000000100200000100200300400000000100000000000100000000100200000000100000000100200300000000000100000100000000100000000100000100200300000000100000100000000100200300000000100200000000100200300400500600700000000000100200000100200300000000100200300400500600000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 169 schedule :=
  Lift.checked (k:=168) (rs:=[12, 26, 40, 54, 68, 81, 82, 83, 90, 91, 95, 98, 99, 100, 108, 109, 112, 113, 117, 118, 120, 122, 123, 127, 129, 130, 132, 133, 135, 137, 138, 139, 143, 144, 146, 147, 150, 151, 153, 154, 155, 157, 158, 163, 166, 167]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=168) (rs:=[12, 26, 40, 54, 68, 81, 82, 83, 90, 91, 95, 98, 99, 100, 108, 109, 112, 113, 117, 118, 120, 122, 123, 127, 129, 130, 132, 133, 135, 137, 138, 139, 143, 144, 146, 147, 150, 151, 153, 154, 155, 157, 158, 163, 166, 167]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 169 schedule 8309 (start 20) gridRef14x415 := runRef14x415

theorem grid : Lift.gate 169 14 20 frame split 79876
    (Carrier.stop 169 schedule gridRef14x415) = true := by decide +kernel

theorem entered : Lift.Entry rule 79876 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-16,-30,52,45⟩ 168 20 79876
    (Carrier.stop 169 schedule gridRef14x415) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 79876 ≤ 168 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 79876 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 167 [12, 26, 40, 54, 68, 81, 82, 83, 90, 91, 95, 98, 99, 100, 108, 109, 112, 113, 117, 118, 120, 122, 123, 127, 129, 130, 132, 133, 135, 137, 138, 139, 143, 144, 146, 147, 150, 151, 153, 154, 155, 157, 158, 163, 166, 167]

theorem transferred : RawEntry witness split 79876 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 79876 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 79876 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=79876) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (79876+i)) 1052 (2,-2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=79876) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 168 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 79876 frame ∧
      Highway (fun i => orbit v (79876+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=168) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref14x415
