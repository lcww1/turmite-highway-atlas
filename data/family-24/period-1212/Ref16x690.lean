import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef16x690 230 0xf00000000100200300000100200000100000100000100200000100200300400000100200300000000000100000100200000100000100000100200000100000100200000000100000000100000100000000100200000100000100000000000000000000000100200300400500600000000100200000100000000100000000000000100200300400500600000000000100200300000100000100000000100200000000000100200300000000100000100200300000100000000100000000000100200000000100200300000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e 27 "" 16384 14302
#last_grid gridRef16x690 runRef16x690

namespace Ref16x690
def rule := Lift.literal 229 [14, 30, 46, 62, 78, 95, 99, 100, 103, 104, 105, 107, 108, 110, 114, 116, 117, 121, 122, 123, 126, 127, 129, 131, 135, 136, 137, 144, 145, 146, 147, 149, 150, 152, 155, 156, 163, 164, 165, 166, 167, 168, 169, 171, 173, 176, 177, 179, 181, 182, 184, 185, 188, 190, 193, 195, 197, 200, 202, 203, 204, 208, 213, 216, 218, 220, 223, 227, 228]
def split : Second.Split 14 := ⟨3,7,0,8,5,14,rfl,rfl,rfl⟩
def frame : Frame := ⟨(27,-9),.east⟩
def schedule := 0xf00000000100200300000100200000100000100000100200000100200300400000100200300000000000100000100200000100000100000100200000100000100200000000100000000100000100000000100200000100000100000000000000000000000100200300400500600000000100200000100000000100000000000000100200300400500600000000000100200300000100000100000000100200000000000100200300000000100000100200300000100000000100000000000100200000000100200300000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e

theorem valid : Carrier.Law rule 230 schedule :=
  Lift.checked (k:=229) (rs:=[14, 30, 46, 62, 78, 95, 99, 100, 103, 104, 105, 107, 108, 110, 114, 116, 117, 121, 122, 123, 126, 127, 129, 131, 135, 136, 137, 144, 145, 146, 147, 149, 150, 152, 155, 156, 163, 164, 165, 166, 167, 168, 169, 171, 173, 176, 177, 179, 181, 182, 184, 185, 188, 190, 193, 195, 197, 200, 202, 203, 204, 208, 213, 216, 218, 220, 223, 227, 228]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 14 rule :=
  Lift.compatible (k:=229) (rs:=[14, 30, 46, 62, 78, 95, 99, 100, 103, 104, 105, 107, 108, 110, 114, 116, 117, 121, 122, 123, 126, 127, 129, 131, 135, 136, 137, 144, 145, 146, 147, 149, 150, 152, 155, 156, 163, 164, 165, 166, 167, 168, 169, 171, 173, 176, 177, 179, 181, 182, 184, 185, 188, 190, 193, 195, 197, 200, 202, 203, 204, 208, 213, 216, 218, 220, 223, 227, 228]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 230 schedule 14302 (start 27) gridRef16x690 := runRef16x690

theorem grid : Lift.gate 230 26 27 frame split 132634
    (Carrier.stop 230 schedule gridRef16x690) = true := by decide +kernel

theorem entered : Lift.Entry rule 132634 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-23,-23,52,52⟩ 229 27 132634
    (Carrier.stop 230 schedule gridRef16x690) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 132634 ≤ 229 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 132634 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 228 [14, 30, 46, 62, 78, 95, 99, 100, 103, 104, 105, 107, 108, 110, 114, 116, 117, 121, 122, 123, 126, 127, 129, 131, 135, 136, 137, 144, 145, 146, 147, 149, 150, 152, 155, 156, 163, 164, 165, 166, 167, 168, 169, 171, 173, 176, 177, 179, 181, 182, 184, 185, 188, 190, 193, 195, 197, 200, 202, 203, 204, 208, 213, 216, 218, 220, 223, 227, 228]

theorem transferred : RawEntry witness split 132634 frame ∧ Lift.Compatible 14 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 132634 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 132634 (Lift.period 14) = turns split :=
  Lift.order (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=132634) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (132634+i)) 1212 (2,-2) :=
  Lift.carried (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=132634) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 229 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 132634 frame ∧
      Highway (fun i => orbit v (132634+i)) (Lift.period 14) (twice frame.unit) :=
  Completion.every (B:=229) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref16x690
