import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef14x590 208 0xd00e00f00000000000000000000000000100000100200000000000000100200000100000100000000100000000100200000100200300400000000000100000000100000000000000100200000100200000100000100200000000000000100200000100000100000100200300000100200300000000100000100200300000000100000000100200300400500600000100000000100200300400000000100200000100200000100000000000100200000100200000100000000100000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 16 "" 16384 4769
#last_grid gridRef14x590 runRef14x590

namespace Ref14x590
def rule := Lift.literal 207 [12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 88, 91, 94, 95, 96, 98, 101, 104, 105, 110, 111, 113, 120, 121, 123, 124, 128, 130, 131, 135, 139, 141, 143, 146, 147, 148, 149, 152, 154, 157, 160, 161, 162, 163, 165, 166, 168, 169, 170, 175, 178, 179, 181, 182, 184, 186, 189, 190, 191, 192, 195, 197, 198, 199, 200, 201, 202, 203, 204]
def split : Second.Split 12 := ⟨5,9,7,4,1,5,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-2,-19),.south⟩
def schedule := 0xd00e00f00000000000000000000000000100000100200000000000000100200000100000100000000100000000100200000100200300400000000000100000000100000000000000100200000100200000100000100200000000000000100200000100000100000100200300000100200300000000100000100200300000000100000000100200300400500600000100000000100200300400000000100200000100200000100000000000100200000100200000100000000100000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 208 schedule :=
  Lift.checked (k:=207) (rs:=[12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 88, 91, 94, 95, 96, 98, 101, 104, 105, 110, 111, 113, 120, 121, 123, 124, 128, 130, 131, 135, 139, 141, 143, 146, 147, 148, 149, 152, 154, 157, 160, 161, 162, 163, 165, 166, 168, 169, 170, 175, 178, 179, 181, 182, 184, 186, 189, 190, 191, 192, 195, 197, 198, 199, 200, 201, 202, 203, 204]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=207) (rs:=[12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 88, 91, 94, 95, 96, 98, 101, 104, 105, 110, 111, 113, 120, 121, 123, 124, 128, 130, 131, 135, 139, 141, 143, 146, 147, 148, 149, 152, 154, 157, 160, 161, 162, 163, 165, 166, 168, 169, 170, 175, 178, 179, 181, 182, 184, 186, 189, 190, 191, 192, 195, 197, 198, 199, 200, 201, 202, 203, 204]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 208 schedule 4769 (start 16) gridRef14x590 := runRef14x590

theorem grid : Lift.gate 208 13 16 frame split 37207
    (Carrier.stop 208 schedule gridRef14x590) = true := by decide +kernel

theorem entered : Lift.Entry rule 37207 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-12,-20,37,30⟩ 207 16 37207
    (Carrier.stop 208 schedule gridRef14x590) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 37207 ≤ 207 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 37207 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 204 [12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 88, 91, 94, 95, 96, 98, 101, 104, 105, 110, 111, 113, 120, 121, 123, 124, 128, 130, 131, 135, 139, 141, 143, 146, 147, 148, 149, 152, 154, 157, 160, 161, 162, 163, 165, 166, 168, 169, 170, 175, 178, 179, 181, 182, 184, 186, 189, 190, 191, 192, 195, 197, 198, 199, 200, 201, 202, 203, 204]

theorem transferred : RawEntry witness split 37207 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 37207 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 37207 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=37207) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (37207+i)) 1052 (-2,-2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=37207) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 207 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 37207 frame ∧
      Highway (fun i => orbit v (37207+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=207) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref14x590
