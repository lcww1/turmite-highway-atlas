import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef14x453 207 0xd00000100200300000100000000100000000100000100200000100200000100200000000000100000100000000100000000000000100000100200000000000100200300000000000000100000000000100200300400000000100000100000100200000000000100200300000100000000100200000100000000100200300000100200000100200000000100200300000000100000100000000100200300000000100000100200000000000000100200300400500600700000100000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 22 "" 16384 7858
#last_grid gridRef14x453 runRef14x453

namespace Ref14x453
def rule := Lift.literal 206 [12, 26, 40, 54, 68, 81, 82, 84, 92, 93, 94, 95, 98, 100, 101, 105, 106, 108, 110, 111, 115, 116, 119, 122, 126, 127, 129, 132, 133, 135, 139, 140, 141, 144, 146, 148, 149, 154, 155, 156, 158, 159, 160, 161, 165, 166, 167, 170, 172, 173, 174, 175, 177, 178, 180, 182, 183, 184, 187, 190, 193, 195, 196, 198, 199, 201, 205]
def split : Second.Split 12 := ⟨6,9,1,3,1,11,rfl,rfl,rfl⟩
def frame : Frame := ⟨(19,-7),.east⟩
def schedule := 0xd00000100200300000100000000100000000100000100200000100200000100200000000000100000100000000100000000000000100000100200000000000100200300000000000000100000000000100200300400000000100000100000100200000000000100200300000100000000100200000100000000100200300000100200000100200000000100200300000000100000100000000100200300000000100000100200000000000000100200300400500600700000100000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 207 schedule :=
  Lift.checked (k:=206) (rs:=[12, 26, 40, 54, 68, 81, 82, 84, 92, 93, 94, 95, 98, 100, 101, 105, 106, 108, 110, 111, 115, 116, 119, 122, 126, 127, 129, 132, 133, 135, 139, 140, 141, 144, 146, 148, 149, 154, 155, 156, 158, 159, 160, 161, 165, 166, 167, 170, 172, 173, 174, 175, 177, 178, 180, 182, 183, 184, 187, 190, 193, 195, 196, 198, 199, 201, 205]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=206) (rs:=[12, 26, 40, 54, 68, 81, 82, 84, 92, 93, 94, 95, 98, 100, 101, 105, 106, 108, 110, 111, 115, 116, 119, 122, 126, 127, 129, 132, 133, 135, 139, 140, 141, 144, 146, 148, 149, 154, 155, 156, 158, 159, 160, 161, 165, 166, 167, 170, 172, 173, 174, 175, 177, 178, 180, 182, 183, 184, 187, 190, 193, 195, 196, 198, 199, 201, 205]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 207 schedule 7858 (start 22) gridRef14x453 := runRef14x453

theorem grid : Lift.gate 207 24 22 frame split 68242
    (Carrier.stop 207 schedule gridRef14x453) = true := by decide +kernel

theorem entered : Lift.Entry rule 68242 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-18,-19,44,41⟩ 206 22 68242
    (Carrier.stop 207 schedule gridRef14x453) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 68242 ≤ 206 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 68242 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 205 [12, 26, 40, 54, 68, 81, 82, 84, 92, 93, 94, 95, 98, 100, 101, 105, 106, 108, 110, 111, 115, 116, 119, 122, 126, 127, 129, 132, 133, 135, 139, 140, 141, 144, 146, 148, 149, 154, 155, 156, 158, 159, 160, 161, 165, 166, 167, 170, 172, 173, 174, 175, 177, 178, 180, 182, 183, 184, 187, 190, 193, 195, 196, 198, 199, 201, 205]

theorem transferred : RawEntry witness split 68242 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 68242 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 68242 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=68242) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (68242+i)) 1052 (2,-2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=68242) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 206 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 68242 frame ∧
      Highway (fun i => orbit v (68242+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=206) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref14x453
