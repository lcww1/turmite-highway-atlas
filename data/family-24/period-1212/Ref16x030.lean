import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef16x030 174 0xf01001101200000000100200300000000100000100000000000000100200300400000100200000100000000000000100200300000100000000000100200300400500000100000100200000000000000000100200300000000000000000000000000000100200300000100200000100200300000000000000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e 11 "" 16384 2615
#last_grid gridRef16x030 runRef16x030

namespace Ref16x030
def rule := Lift.literal 173 [14, 30, 46, 62, 78, 93, 94, 95, 96, 97, 101, 104, 108, 109, 110, 111, 112, 113, 114, 115, 116, 120, 121, 122, 123, 124, 127, 129, 135, 136, 137, 139, 143, 144, 145, 146, 148, 151, 156, 157, 158, 159, 161, 163, 164, 168, 169]
def split : Second.Split 14 := ⟨11,10,14,0,2,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(0,-17),.south⟩
def schedule := 0xf01001101200000000100200300000000100000100000000000000100200300400000100200000100000000000000100200300000100000000000100200300400500000100000100200000000000000000100200300000000000000000000000000000100200300000100200000100200300000000000000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e

theorem valid : Carrier.Law rule 174 schedule :=
  Lift.checked (k:=173) (rs:=[14, 30, 46, 62, 78, 93, 94, 95, 96, 97, 101, 104, 108, 109, 110, 111, 112, 113, 114, 115, 116, 120, 121, 122, 123, 124, 127, 129, 135, 136, 137, 139, 143, 144, 145, 146, 148, 151, 156, 157, 158, 159, 161, 163, 164, 168, 169]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 14 rule :=
  Lift.compatible (k:=173) (rs:=[14, 30, 46, 62, 78, 93, 94, 95, 96, 97, 101, 104, 108, 109, 110, 111, 112, 113, 114, 115, 116, 120, 121, 122, 123, 124, 127, 129, 135, 136, 137, 139, 143, 144, 145, 146, 148, 151, 156, 157, 158, 159, 161, 163, 164, 168, 169]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 174 schedule 2615 (start 11) gridRef16x030 := runRef16x030

theorem grid : Lift.gate 174 13 11 frame split 29211
    (Carrier.stop 174 schedule gridRef16x030) = true := by decide +kernel

theorem entered : Lift.Entry rule 29211 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-7,-18,28,32⟩ 173 11 29211
    (Carrier.stop 174 schedule gridRef16x030) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 29211 ≤ 173 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 29211 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 169 [14, 30, 46, 62, 78, 93, 94, 95, 96, 97, 101, 104, 108, 109, 110, 111, 112, 113, 114, 115, 116, 120, 121, 122, 123, 124, 127, 129, 135, 136, 137, 139, 143, 144, 145, 146, 148, 151, 156, 157, 158, 159, 161, 163, 164, 168, 169]

theorem transferred : RawEntry witness split 29211 frame ∧ Lift.Compatible 14 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 29211 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 29211 (Lift.period 14) = turns split :=
  Lift.order (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=29211) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (29211+i)) 1212 (-2,-2) :=
  Lift.carried (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=29211) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 173 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 29211 frame ∧
      Highway (fun i => orbit v (29211+i)) (Lift.period 14) (twice frame.unit) :=
  Completion.every (B:=173) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref16x030
