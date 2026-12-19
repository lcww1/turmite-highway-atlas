import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef14x271 206 0xd00000100200300400000000000100200000000000100000100200000000100200000000100200000000100000000100200000100000000100000000100200000000100200300400500600700000100200300400500000000100000000100200300400000100000100000000100200300400000000000100200300000100000000100200300400500600700800000000100000000100200000000100000000000100200300000000000000100200300000100000100200000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 20 "" 16384 6453
#last_grid gridRef14x271 runRef14x271

namespace Ref14x271
def rule := Lift.literal 205 [12, 26, 40, 54, 68, 81, 82, 83, 86, 88, 92, 93, 94, 95, 99, 100, 101, 103, 104, 107, 108, 110, 111, 120, 121, 123, 127, 128, 129, 134, 135, 137, 139, 144, 145, 147, 148, 154, 162, 163, 166, 167, 169, 170, 172, 175, 176, 178, 179, 182, 183, 186, 187, 190, 192, 193, 194, 197, 198, 199, 204]
def split : Second.Split 12 := ⟨8,1,1,1,9,11,rfl,rfl,rfl⟩
def frame : Frame := ⟨(22,-6),.east⟩
def schedule := 0xd00000100200300400000000000100200000000000100000100200000000100200000000100200000000100000000100200000100000000100000000100200000000100200300400500600700000100200300400500000000100000000100200300400000100000100000000100200300400000000000100200300000100000000100200300400500600700800000000100000000100200000000100000000000100200300000000000000100200300000100000100200000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 206 schedule :=
  Lift.checked (k:=205) (rs:=[12, 26, 40, 54, 68, 81, 82, 83, 86, 88, 92, 93, 94, 95, 99, 100, 101, 103, 104, 107, 108, 110, 111, 120, 121, 123, 127, 128, 129, 134, 135, 137, 139, 144, 145, 147, 148, 154, 162, 163, 166, 167, 169, 170, 172, 175, 176, 178, 179, 182, 183, 186, 187, 190, 192, 193, 194, 197, 198, 199, 204]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=205) (rs:=[12, 26, 40, 54, 68, 81, 82, 83, 86, 88, 92, 93, 94, 95, 99, 100, 101, 103, 104, 107, 108, 110, 111, 120, 121, 123, 127, 128, 129, 134, 135, 137, 139, 144, 145, 147, 148, 154, 162, 163, 166, 167, 169, 170, 172, 175, 176, 178, 179, 182, 183, 186, 187, 190, 192, 193, 194, 197, 198, 199, 204]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 206 schedule 6453 (start 20) gridRef14x271 := runRef14x271

theorem grid : Lift.gate 206 23 20 frame split 57740
    (Carrier.stop 206 schedule gridRef14x271) = true := by decide +kernel

theorem entered : Lift.Entry rule 57740 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-16,-17,45,35⟩ 205 20 57740
    (Carrier.stop 206 schedule gridRef14x271) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 57740 ≤ 205 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 57740 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 204 [12, 26, 40, 54, 68, 81, 82, 83, 86, 88, 92, 93, 94, 95, 99, 100, 101, 103, 104, 107, 108, 110, 111, 120, 121, 123, 127, 128, 129, 134, 135, 137, 139, 144, 145, 147, 148, 154, 162, 163, 166, 167, 169, 170, 172, 175, 176, 178, 179, 182, 183, 186, 187, 190, 192, 193, 194, 197, 198, 199, 204]

theorem transferred : RawEntry witness split 57740 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 57740 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 57740 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=57740) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (57740+i)) 1052 (2,-2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=57740) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 205 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 57740 frame ∧
      Highway (fun i => orbit v (57740+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=205) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref14x271
