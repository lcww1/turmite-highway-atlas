import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef16x824 197 0xf01001100000100000100000100200000000000100200300000100200000000100000000000000000100000100200000000000100000000000000100200300400000100200000000000000000100000000100200300000100000000000100200300400500000100000100200000000000000000100200300000000000000000000000000000100200300000100200000100200300000000000000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e 17 "" 16384 5841
#last_grid gridRef16x824 runRef16x824

namespace Ref16x824
def rule := Lift.literal 196 [14, 30, 46, 62, 78, 93, 94, 95, 96, 97, 101, 104, 108, 109, 110, 111, 112, 113, 114, 115, 116, 120, 121, 122, 123, 124, 127, 129, 135, 136, 137, 139, 143, 144, 146, 147, 148, 149, 150, 153, 158, 159, 160, 161, 163, 164, 165, 168, 170, 171, 172, 173, 174, 176, 177, 180, 184, 185, 186, 189, 191, 193]
def split : Second.Split 14 := ⟨4,2,14,7,10,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-2,-19),.south⟩
def schedule := 0xf01001100000100000100000100200000000000100200300000100200000000100000000000000000100000100200000000000100000000000000100200300400000100200000000000000000100000000100200300000100000000000100200300400500000100000100200000000000000000100200300000000000000000000000000000100200300000100200000100200300000000000000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e

theorem valid : Carrier.Law rule 197 schedule :=
  Lift.checked (k:=196) (rs:=[14, 30, 46, 62, 78, 93, 94, 95, 96, 97, 101, 104, 108, 109, 110, 111, 112, 113, 114, 115, 116, 120, 121, 122, 123, 124, 127, 129, 135, 136, 137, 139, 143, 144, 146, 147, 148, 149, 150, 153, 158, 159, 160, 161, 163, 164, 165, 168, 170, 171, 172, 173, 174, 176, 177, 180, 184, 185, 186, 189, 191, 193]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 14 rule :=
  Lift.compatible (k:=196) (rs:=[14, 30, 46, 62, 78, 93, 94, 95, 96, 97, 101, 104, 108, 109, 110, 111, 112, 113, 114, 115, 116, 120, 121, 122, 123, 124, 127, 129, 135, 136, 137, 139, 143, 144, 146, 147, 148, 149, 150, 153, 158, 159, 160, 161, 163, 164, 165, 168, 170, 171, 172, 173, 174, 176, 177, 180, 184, 185, 186, 189, 191, 193]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 197 schedule 5841 (start 17) gridRef16x824 := runRef16x824

theorem grid : Lift.gate 197 13 17 frame split 49779
    (Carrier.stop 197 schedule gridRef16x824) = true := by decide +kernel

theorem entered : Lift.Entry rule 49779 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-13,-20,35,34⟩ 196 17 49779
    (Carrier.stop 197 schedule gridRef16x824) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 49779 ≤ 196 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 49779 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 193 [14, 30, 46, 62, 78, 93, 94, 95, 96, 97, 101, 104, 108, 109, 110, 111, 112, 113, 114, 115, 116, 120, 121, 122, 123, 124, 127, 129, 135, 136, 137, 139, 143, 144, 146, 147, 148, 149, 150, 153, 158, 159, 160, 161, 163, 164, 165, 168, 170, 171, 172, 173, 174, 176, 177, 180, 184, 185, 186, 189, 191, 193]

theorem transferred : RawEntry witness split 49779 frame ∧ Lift.Compatible 14 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 49779 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 49779 (Lift.period 14) = turns split :=
  Lift.order (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=49779) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (49779+i)) 1212 (-2,-2) :=
  Lift.carried (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=49779) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 196 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 49779 frame ∧
      Highway (fun i => orbit v (49779+i)) (Lift.period 14) (twice frame.unit) :=
  Completion.every (B:=196) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref16x824
