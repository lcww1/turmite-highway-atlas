import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef16x584 210 0xf00000000000000000000100000100200300000100000000000100200000100000100000000000100200000100200300000000000100200000100000100200000000000100200000100200000100200300400000000000000100200300400000000000000000100200300400500000100200300000000100000100000000000000100200000000000100000000100200000100200000100200300000100000100000000100000000100000100000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e 13 "" 16384 7257
#last_grid gridRef16x584 runRef16x584

namespace Ref16x584
def rule := Lift.literal 209 [14, 30, 46, 62, 78, 93, 94, 96, 98, 99, 101, 102, 104, 106, 110, 113, 116, 117, 119, 120, 121, 124, 125, 126, 127, 129, 131, 132, 136, 142, 143, 144, 145, 146, 151, 152, 153, 154, 159, 162, 165, 166, 167, 170, 172, 175, 176, 177, 181, 184, 185, 186, 188, 190, 193, 194, 195, 197, 201, 203, 204, 205, 206, 207, 208]
def split : Second.Split 14 := ⟨2,12,14,9,0,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(0,-17),.south⟩
def schedule := 0xf00000000000000000000100000100200300000100000000000100200000100000100000000000100200000100200300000000000100200000100000100200000000000100200000100200000100200300400000000000000100200300400000000000000000100200300400500000100200300000000100000100000000000000100200000000000100000000100200000100200000100200300000100000100000000100000000100000100000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e

theorem valid : Carrier.Law rule 210 schedule :=
  Lift.checked (k:=209) (rs:=[14, 30, 46, 62, 78, 93, 94, 96, 98, 99, 101, 102, 104, 106, 110, 113, 116, 117, 119, 120, 121, 124, 125, 126, 127, 129, 131, 132, 136, 142, 143, 144, 145, 146, 151, 152, 153, 154, 159, 162, 165, 166, 167, 170, 172, 175, 176, 177, 181, 184, 185, 186, 188, 190, 193, 194, 195, 197, 201, 203, 204, 205, 206, 207, 208]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 14 rule :=
  Lift.compatible (k:=209) (rs:=[14, 30, 46, 62, 78, 93, 94, 96, 98, 99, 101, 102, 104, 106, 110, 113, 116, 117, 119, 120, 121, 124, 125, 126, 127, 129, 131, 132, 136, 142, 143, 144, 145, 146, 151, 152, 153, 154, 159, 162, 165, 166, 167, 170, 172, 175, 176, 177, 181, 184, 185, 186, 188, 190, 193, 194, 195, 197, 201, 203, 204, 205, 206, 207, 208]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 210 schedule 7257 (start 13) gridRef16x584 := runRef16x584

theorem grid : Lift.gate 210 13 13 frame split 72779
    (Carrier.stop 210 schedule gridRef16x584) = true := by decide +kernel

theorem entered : Lift.Entry rule 72779 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-9,-18,39,43⟩ 209 13 72779
    (Carrier.stop 210 schedule gridRef16x584) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 72779 ≤ 209 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 72779 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 208 [14, 30, 46, 62, 78, 93, 94, 96, 98, 99, 101, 102, 104, 106, 110, 113, 116, 117, 119, 120, 121, 124, 125, 126, 127, 129, 131, 132, 136, 142, 143, 144, 145, 146, 151, 152, 153, 154, 159, 162, 165, 166, 167, 170, 172, 175, 176, 177, 181, 184, 185, 186, 188, 190, 193, 194, 195, 197, 201, 203, 204, 205, 206, 207, 208]

theorem transferred : RawEntry witness split 72779 frame ∧ Lift.Compatible 14 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 72779 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 72779 (Lift.period 14) = turns split :=
  Lift.order (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=72779) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (72779+i)) 1212 (-2,-2) :=
  Lift.carried (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=72779) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 209 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 72779 frame ∧
      Highway (fun i => orbit v (72779+i)) (Lift.period 14) (twice frame.unit) :=
  Completion.every (B:=209) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref16x584
