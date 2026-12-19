import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef16x284 193 0xf01001100000100000100200000000100000000100200300000100200000100200300400500000000000100000000100000000100000100000000100000100000100200000100000100000100200000100000000100200300000100000100200000000100200300400000000000100000000000000000000000100000000000100200000000100000000100000100000100200000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e 22 "" 16384 4795
#last_grid gridRef16x284 runRef16x284

namespace Ref16x284
def rule := Lift.literal 192 [14, 30, 46, 62, 78, 93, 94, 97, 99, 101, 102, 104, 105, 108, 109, 110, 112, 113, 114, 115, 116, 117, 118, 120, 121, 122, 127, 128, 131, 133, 137, 138, 140, 143, 145, 147, 150, 152, 154, 155, 157, 159, 160, 162, 163, 165, 166, 167, 173, 176, 180, 181, 183, 184, 187, 189]
def split : Second.Split 14 := ⟨10,7,0,1,5,14,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-14,-5),.south⟩
def schedule := 0xf01001100000100000100200000000100000000100200300000100200000100200300400500000000000100000000100000000100000100000000100000100000100200000100000100000100200000100000000100200300000100000100200000000100200300400000000000100000000000000000000000100000000000100200000000100000000100000100000100200000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e

theorem valid : Carrier.Law rule 193 schedule :=
  Lift.checked (k:=192) (rs:=[14, 30, 46, 62, 78, 93, 94, 97, 99, 101, 102, 104, 105, 108, 109, 110, 112, 113, 114, 115, 116, 117, 118, 120, 121, 122, 127, 128, 131, 133, 137, 138, 140, 143, 145, 147, 150, 152, 154, 155, 157, 159, 160, 162, 163, 165, 166, 167, 173, 176, 180, 181, 183, 184, 187, 189]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 14 rule :=
  Lift.compatible (k:=192) (rs:=[14, 30, 46, 62, 78, 93, 94, 97, 99, 101, 102, 104, 105, 108, 109, 110, 112, 113, 114, 115, 116, 117, 118, 120, 121, 122, 127, 128, 131, 133, 137, 138, 140, 143, 145, 147, 150, 152, 154, 155, 157, 159, 160, 162, 163, 165, 166, 167, 173, 176, 180, 181, 183, 184, 187, 189]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 193 schedule 4795 (start 22) gridRef16x284 := runRef16x284

theorem grid : Lift.gate 193 22 22 frame split 41139
    (Carrier.stop 193 schedule gridRef16x284) = true := by decide +kernel

theorem entered : Lift.Entry rule 41139 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-18,-15,34,29⟩ 192 22 41139
    (Carrier.stop 193 schedule gridRef16x284) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 41139 ≤ 192 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 41139 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 189 [14, 30, 46, 62, 78, 93, 94, 97, 99, 101, 102, 104, 105, 108, 109, 110, 112, 113, 114, 115, 116, 117, 118, 120, 121, 122, 127, 128, 131, 133, 137, 138, 140, 143, 145, 147, 150, 152, 154, 155, 157, 159, 160, 162, 163, 165, 166, 167, 173, 176, 180, 181, 183, 184, 187, 189]

theorem transferred : RawEntry witness split 41139 frame ∧ Lift.Compatible 14 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 41139 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 41139 (Lift.period 14) = turns split :=
  Lift.order (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=41139) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (41139+i)) 1212 (-2,-2) :=
  Lift.carried (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=41139) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 192 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 41139 frame ∧
      Highway (fun i => orbit v (41139+i)) (Lift.period 14) (twice frame.unit) :=
  Completion.every (B:=192) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref16x284
