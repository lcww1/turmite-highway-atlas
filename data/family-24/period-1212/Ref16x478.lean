import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef16x478 198 0xf00000100000000000100000100200000000000100000100200300400500000100200300400500600700000000000000000000100200300000100200000100000000100000100200300000000100200300000100200000100200000000000100000000000100000100000100200300400500600000100000000100200000000100200000100200000100000000100000000100200300400500000000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e 17 "" 16384 2879
#last_grid gridRef16x478 runRef16x478

namespace Ref16x478
def rule := Lift.literal 197 [14, 30, 46, 62, 78, 93, 94, 95, 101, 102, 104, 105, 107, 110, 113, 114, 117, 118, 120, 127, 129, 131, 132, 133, 135, 136, 137, 140, 143, 147, 148, 152, 154, 155, 157, 160, 164, 165, 166, 167, 168, 169, 177, 183, 185, 186, 187, 190, 192, 193, 194, 196]
def split : Second.Split 14 := ⟨2,5,13,9,7,1,rfl,rfl,rfl⟩
def frame : Frame := ⟨(18,-6),.east⟩
def schedule := 0xf00000100000000000100000100200000000000100000100200300400500000100200300400500600700000000000000000000100200300000100200000100000000100000100200300000000100200300000100200000100200000000000100000000000100000100000100200300400500600000100000000100200000000100200000100200000100000000100000000100200300400500000000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e

theorem valid : Carrier.Law rule 198 schedule :=
  Lift.checked (k:=197) (rs:=[14, 30, 46, 62, 78, 93, 94, 95, 101, 102, 104, 105, 107, 110, 113, 114, 117, 118, 120, 127, 129, 131, 132, 133, 135, 136, 137, 140, 143, 147, 148, 152, 154, 155, 157, 160, 164, 165, 166, 167, 168, 169, 177, 183, 185, 186, 187, 190, 192, 193, 194, 196]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 14 rule :=
  Lift.compatible (k:=197) (rs:=[14, 30, 46, 62, 78, 93, 94, 95, 101, 102, 104, 105, 107, 110, 113, 114, 117, 118, 120, 127, 129, 131, 132, 133, 135, 136, 137, 140, 143, 147, 148, 152, 154, 155, 157, 160, 164, 165, 166, 167, 168, 169, 177, 183, 185, 186, 187, 190, 192, 193, 194, 196]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 198 schedule 2879 (start 17) gridRef16x478 := runRef16x478

theorem grid : Lift.gate 198 19 17 frame split 38320
    (Carrier.stop 198 schedule gridRef16x478) = true := by decide +kernel

theorem entered : Lift.Entry rule 38320 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-13,-13,41,29⟩ 197 17 38320
    (Carrier.stop 198 schedule gridRef16x478) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 38320 ≤ 197 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 38320 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 196 [14, 30, 46, 62, 78, 93, 94, 95, 101, 102, 104, 105, 107, 110, 113, 114, 117, 118, 120, 127, 129, 131, 132, 133, 135, 136, 137, 140, 143, 147, 148, 152, 154, 155, 157, 160, 164, 165, 166, 167, 168, 169, 177, 183, 185, 186, 187, 190, 192, 193, 194, 196]

theorem transferred : RawEntry witness split 38320 frame ∧ Lift.Compatible 14 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 38320 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 38320 (Lift.period 14) = turns split :=
  Lift.order (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=38320) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (38320+i)) 1212 (2,-2) :=
  Lift.carried (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=38320) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 197 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 38320 frame ∧
      Highway (fun i => orbit v (38320+i)) (Lift.period 14) (twice frame.unit) :=
  Completion.every (B:=197) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref16x478
