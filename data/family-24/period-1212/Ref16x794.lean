import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef16x794 164 0xf00000100200000000100000100000000000000100000100000100000000100000000000000000100000100200300400000000100000000100200300400000000000100000000000000000000000100000000000100200000000100000000100000100000100200000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e 25 "" 16384 3663
#last_grid gridRef16x794 runRef16x794

namespace Ref16x794
def rule := Lift.literal 163 [14, 30, 46, 62, 78, 93, 94, 97, 99, 101, 102, 104, 105, 108, 109, 110, 112, 113, 114, 115, 116, 117, 118, 120, 121, 122, 127, 128, 130, 131, 136, 138, 139, 140, 141, 142, 144, 145, 147, 149, 151, 152, 153, 154, 156, 158, 159, 162]
def split : Second.Split 14 := ⟨7,12,0,4,0,14,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-18,-9),.south⟩
def schedule := 0xf00000100200000000100000100000000000000100000100000100000000100000000000000000100000100200300400000000100000000100200300400000000000100000000000000000000000100000000000100200000000100000000100000100000100200000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e

theorem valid : Carrier.Law rule 164 schedule :=
  Lift.checked (k:=163) (rs:=[14, 30, 46, 62, 78, 93, 94, 97, 99, 101, 102, 104, 105, 108, 109, 110, 112, 113, 114, 115, 116, 117, 118, 120, 121, 122, 127, 128, 130, 131, 136, 138, 139, 140, 141, 142, 144, 145, 147, 149, 151, 152, 153, 154, 156, 158, 159, 162]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 14 rule :=
  Lift.compatible (k:=163) (rs:=[14, 30, 46, 62, 78, 93, 94, 97, 99, 101, 102, 104, 105, 108, 109, 110, 112, 113, 114, 115, 116, 117, 118, 120, 121, 122, 127, 128, 130, 131, 136, 138, 139, 140, 141, 142, 144, 145, 147, 149, 151, 152, 153, 154, 156, 158, 159, 162]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 164 schedule 3663 (start 25) gridRef16x794 := runRef16x794

theorem grid : Lift.gate 164 16 25 frame split 34443
    (Carrier.stop 164 schedule gridRef16x794) = true := by decide +kernel

theorem entered : Lift.Entry rule 34443 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-21,-13,34,26⟩ 163 25 34443
    (Carrier.stop 164 schedule gridRef16x794) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 34443 ≤ 163 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 34443 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 162 [14, 30, 46, 62, 78, 93, 94, 97, 99, 101, 102, 104, 105, 108, 109, 110, 112, 113, 114, 115, 116, 117, 118, 120, 121, 122, 127, 128, 130, 131, 136, 138, 139, 140, 141, 142, 144, 145, 147, 149, 151, 152, 153, 154, 156, 158, 159, 162]

theorem transferred : RawEntry witness split 34443 frame ∧ Lift.Compatible 14 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 34443 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 34443 (Lift.period 14) = turns split :=
  Lift.order (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=34443) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (34443+i)) 1212 (-2,-2) :=
  Lift.carried (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=34443) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 163 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 34443 frame ∧
      Highway (fun i => orbit v (34443+i)) (Lift.period 14) (twice frame.unit) :=
  Completion.every (B:=163) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref16x794
