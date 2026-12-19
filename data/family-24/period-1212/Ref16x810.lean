import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef16x810 212 0xf01001100000100000100200300000100000000100200000000100200000100000000100200300400000000100000000100200000000100200300000100000100200300000000000000000000000000100000000000000100000000000000100000000100200300000100000100200300400000000000000100200300000000100000000000000000000100000000100200300400000000000000000100000100200000000100000000000000100000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e 24 "" 16384 8286
#last_grid gridRef16x810 runRef16x810

namespace Ref16x810
def rule := Lift.literal 211 [14, 30, 46, 62, 78, 95, 97, 98, 99, 100, 102, 103, 106, 108, 109, 110, 111, 112, 117, 118, 120, 121, 122, 123, 124, 125, 127, 128, 132, 133, 134, 135, 140, 142, 146, 147, 149, 150, 151, 152, 154, 155, 156, 157, 159, 160, 161, 162, 163, 164, 165, 166, 170, 172, 176, 177, 180, 181, 183, 184, 189, 190, 192, 195, 196, 199, 200, 202, 206, 208]
def split : Second.Split 14 := ⟨4,2,0,7,10,14,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-17,-4),.south⟩
def schedule := 0xf01001100000100000100200300000100000000100200000000100200000100000000100200300400000000100000000100200000000100200300000100000100200300000000000000000000000000100000000000000100000000000000100000000100200300000100000100200300400000000000000100200300000000100000000000000000000100000000100200300400000000000000000100000100200000000100000000000000100000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e

theorem valid : Carrier.Law rule 212 schedule :=
  Lift.checked (k:=211) (rs:=[14, 30, 46, 62, 78, 95, 97, 98, 99, 100, 102, 103, 106, 108, 109, 110, 111, 112, 117, 118, 120, 121, 122, 123, 124, 125, 127, 128, 132, 133, 134, 135, 140, 142, 146, 147, 149, 150, 151, 152, 154, 155, 156, 157, 159, 160, 161, 162, 163, 164, 165, 166, 170, 172, 176, 177, 180, 181, 183, 184, 189, 190, 192, 195, 196, 199, 200, 202, 206, 208]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 14 rule :=
  Lift.compatible (k:=211) (rs:=[14, 30, 46, 62, 78, 95, 97, 98, 99, 100, 102, 103, 106, 108, 109, 110, 111, 112, 117, 118, 120, 121, 122, 123, 124, 125, 127, 128, 132, 133, 134, 135, 140, 142, 146, 147, 149, 150, 151, 152, 154, 155, 156, 157, 159, 160, 161, 162, 163, 164, 165, 166, 170, 172, 176, 177, 180, 181, 183, 184, 189, 190, 192, 195, 196, 199, 200, 202, 206, 208]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 212 schedule 8286 (start 24) gridRef16x810 := runRef16x810

theorem grid : Lift.gate 212 22 24 frame split 62037
    (Carrier.stop 212 schedule gridRef16x810) = true := by decide +kernel

theorem entered : Lift.Entry rule 62037 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-20,-14,36,40⟩ 211 24 62037
    (Carrier.stop 212 schedule gridRef16x810) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 62037 ≤ 211 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 62037 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 208 [14, 30, 46, 62, 78, 95, 97, 98, 99, 100, 102, 103, 106, 108, 109, 110, 111, 112, 117, 118, 120, 121, 122, 123, 124, 125, 127, 128, 132, 133, 134, 135, 140, 142, 146, 147, 149, 150, 151, 152, 154, 155, 156, 157, 159, 160, 161, 162, 163, 164, 165, 166, 170, 172, 176, 177, 180, 181, 183, 184, 189, 190, 192, 195, 196, 199, 200, 202, 206, 208]

theorem transferred : RawEntry witness split 62037 frame ∧ Lift.Compatible 14 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 62037 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 62037 (Lift.period 14) = turns split :=
  Lift.order (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=62037) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (62037+i)) 1212 (-2,-2) :=
  Lift.carried (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=62037) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 211 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 62037 frame ∧
      Highway (fun i => orbit v (62037+i)) (Lift.period 14) (twice frame.unit) :=
  Completion.every (B:=211) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref16x810
