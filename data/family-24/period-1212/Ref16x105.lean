import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef16x105 208 0xf00000000100000000000000000100200000000000100200300400000100200000100000100200300000000100200000100200300000100000100200300000000000000000000000000100000000000000100000000000000100000000100200300000100000100200300400000000000000100200300000000100000000000000000000100000000100200300400000000000000000100000100200000000100000000000000100000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e 24 "" 16384 5188
#last_grid gridRef16x105 runRef16x105

namespace Ref16x105
def rule := Lift.literal 207 [14, 30, 46, 62, 78, 95, 97, 98, 99, 100, 102, 103, 106, 108, 109, 110, 111, 112, 117, 118, 120, 121, 122, 123, 124, 125, 127, 128, 132, 133, 134, 135, 140, 142, 146, 147, 149, 150, 151, 152, 154, 155, 156, 157, 159, 160, 161, 162, 163, 164, 165, 166, 170, 172, 176, 179, 180, 184, 186, 189, 194, 195, 196, 199, 200, 201, 202, 203, 205, 206]
def split : Second.Split 14 := ⟨0,7,0,11,5,14,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-17,-4),.south⟩
def schedule := 0xf00000000100000000000000000100200000000000100200300400000100200000100000100200300000000100200000100200300000100000100200300000000000000000000000000100000000000000100000000000000100000000100200300000100000100200300400000000000000100200300000000100000000000000000000100000000100200300400000000000000000100000100200000000100000000000000100000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e

theorem valid : Carrier.Law rule 208 schedule :=
  Lift.checked (k:=207) (rs:=[14, 30, 46, 62, 78, 95, 97, 98, 99, 100, 102, 103, 106, 108, 109, 110, 111, 112, 117, 118, 120, 121, 122, 123, 124, 125, 127, 128, 132, 133, 134, 135, 140, 142, 146, 147, 149, 150, 151, 152, 154, 155, 156, 157, 159, 160, 161, 162, 163, 164, 165, 166, 170, 172, 176, 179, 180, 184, 186, 189, 194, 195, 196, 199, 200, 201, 202, 203, 205, 206]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 14 rule :=
  Lift.compatible (k:=207) (rs:=[14, 30, 46, 62, 78, 95, 97, 98, 99, 100, 102, 103, 106, 108, 109, 110, 111, 112, 117, 118, 120, 121, 122, 123, 124, 125, 127, 128, 132, 133, 134, 135, 140, 142, 146, 147, 149, 150, 151, 152, 154, 155, 156, 157, 159, 160, 161, 162, 163, 164, 165, 166, 170, 172, 176, 179, 180, 184, 186, 189, 194, 195, 196, 199, 200, 201, 202, 203, 205, 206]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 208 schedule 5188 (start 24) gridRef16x105 := runRef16x105

theorem grid : Lift.gate 208 23 24 frame split 45277
    (Carrier.stop 208 schedule gridRef16x105) = true := by decide +kernel

theorem entered : Lift.Entry rule 45277 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-20,-15,32,37⟩ 207 24 45277
    (Carrier.stop 208 schedule gridRef16x105) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 45277 ≤ 207 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 45277 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 206 [14, 30, 46, 62, 78, 95, 97, 98, 99, 100, 102, 103, 106, 108, 109, 110, 111, 112, 117, 118, 120, 121, 122, 123, 124, 125, 127, 128, 132, 133, 134, 135, 140, 142, 146, 147, 149, 150, 151, 152, 154, 155, 156, 157, 159, 160, 161, 162, 163, 164, 165, 166, 170, 172, 176, 179, 180, 184, 186, 189, 194, 195, 196, 199, 200, 201, 202, 203, 205, 206]

theorem transferred : RawEntry witness split 45277 frame ∧ Lift.Compatible 14 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 45277 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 45277 (Lift.period 14) = turns split :=
  Lift.order (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=45277) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (45277+i)) 1212 (-2,-2) :=
  Lift.carried (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=45277) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 207 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 45277 frame ∧
      Highway (fun i => orbit v (45277+i)) (Lift.period 14) (twice frame.unit) :=
  Completion.every (B:=207) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref16x105
