import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef16x136 187 0xf01001100000000100000100200000100000000100000000100200000100000000000000100200000000000100000100000100000100200300000000100200300000100200000100200000000000100000000000100000100000100200300400500600000100000000100200000000100200000100200000100000000100000000100200300400500000000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e 11 "" 16384 1817
#last_grid gridRef16x136 runRef16x136

namespace Ref16x136
def rule := Lift.literal 186 [14, 30, 46, 62, 78, 93, 94, 95, 101, 102, 104, 105, 107, 110, 113, 114, 117, 118, 120, 127, 129, 131, 132, 133, 135, 136, 137, 140, 143, 147, 148, 152, 154, 156, 158, 159, 160, 163, 164, 165, 166, 168, 171, 172, 174, 175, 177, 180, 182, 183]
def split : Second.Split 14 := ⟨11,3,13,0,9,1,rfl,rfl,rfl⟩
def frame : Frame := ⟨(18,-6),.east⟩
def schedule := 0xf01001100000000100000100200000100000000100000000100200000100000000000000100200000000000100000100000100000100200300000000100200300000100200000100200000000000100000000000100000100000100200300400500600000100000000100200000000100200000100200000100000000100000000100200300400500000000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e

theorem valid : Carrier.Law rule 187 schedule :=
  Lift.checked (k:=186) (rs:=[14, 30, 46, 62, 78, 93, 94, 95, 101, 102, 104, 105, 107, 110, 113, 114, 117, 118, 120, 127, 129, 131, 132, 133, 135, 136, 137, 140, 143, 147, 148, 152, 154, 156, 158, 159, 160, 163, 164, 165, 166, 168, 171, 172, 174, 175, 177, 180, 182, 183]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 14 rule :=
  Lift.compatible (k:=186) (rs:=[14, 30, 46, 62, 78, 93, 94, 95, 101, 102, 104, 105, 107, 110, 113, 114, 117, 118, 120, 127, 129, 131, 132, 133, 135, 136, 137, 140, 143, 147, 148, 152, 154, 156, 158, 159, 160, 163, 164, 165, 166, 168, 171, 172, 174, 175, 177, 180, 182, 183]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 187 schedule 1817 (start 11) gridRef16x136 := runRef16x136

theorem grid : Lift.gate 187 21 11 frame split 24532
    (Carrier.stop 187 schedule gridRef16x136) = true := by decide +kernel

theorem entered : Lift.Entry rule 24532 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-7,-15,27,27⟩ 186 11 24532
    (Carrier.stop 187 schedule gridRef16x136) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 24532 ≤ 186 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 24532 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 183 [14, 30, 46, 62, 78, 93, 94, 95, 101, 102, 104, 105, 107, 110, 113, 114, 117, 118, 120, 127, 129, 131, 132, 133, 135, 136, 137, 140, 143, 147, 148, 152, 154, 156, 158, 159, 160, 163, 164, 165, 166, 168, 171, 172, 174, 175, 177, 180, 182, 183]

theorem transferred : RawEntry witness split 24532 frame ∧ Lift.Compatible 14 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 24532 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 24532 (Lift.period 14) = turns split :=
  Lift.order (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=24532) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (24532+i)) 1212 (2,-2) :=
  Lift.carried (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=24532) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 186 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 24532 frame ∧
      Highway (fun i => orbit v (24532+i)) (Lift.period 14) (twice frame.unit) :=
  Completion.every (B:=186) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref16x136
