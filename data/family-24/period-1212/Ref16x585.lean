import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef16x585 201 0xf01000000000100200000000000100000100200300000100200300400500600000100200300400500600700000000100200000100200300400000000100200300000000100200000000100000100000000000000000100000000000100000000000000100200000100000100000000100200300400500600700000000000000100200300400000100000000100000000000100200300400500600000000000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e 20 "" 16384 3781
#last_grid gridRef16x585 runRef16x585

namespace Ref16x585
def rule := Lift.literal 200 [14, 30, 46, 62, 78, 94, 95, 96, 97, 104, 105, 106, 108, 109, 111, 116, 117, 118, 119, 127, 128, 130, 132, 135, 136, 137, 138, 140, 141, 142, 144, 145, 146, 147, 148, 150, 152, 153, 156, 157, 161, 162, 167, 170, 171, 179, 186, 190, 192, 193, 194, 197, 198]
def split : Second.Split 14 := ⟨3,0,0,8,12,14,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-10,-11),.south⟩
def schedule := 0xf01000000000100200000000000100000100200300000100200300400500600000100200300400500600700000000100200000100200300400000000100200300000000100200000000100000100000000000000000100000000000100000000000000100200000100000100000000100200300400500600700000000000000100200300400000100000000100000000000100200300400500600000000000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e

theorem valid : Carrier.Law rule 201 schedule :=
  Lift.checked (k:=200) (rs:=[14, 30, 46, 62, 78, 94, 95, 96, 97, 104, 105, 106, 108, 109, 111, 116, 117, 118, 119, 127, 128, 130, 132, 135, 136, 137, 138, 140, 141, 142, 144, 145, 146, 147, 148, 150, 152, 153, 156, 157, 161, 162, 167, 170, 171, 179, 186, 190, 192, 193, 194, 197, 198]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 14 rule :=
  Lift.compatible (k:=200) (rs:=[14, 30, 46, 62, 78, 94, 95, 96, 97, 104, 105, 106, 108, 109, 111, 116, 117, 118, 119, 127, 128, 130, 132, 135, 136, 137, 138, 140, 141, 142, 144, 145, 146, 147, 148, 150, 152, 153, 156, 157, 161, 162, 167, 170, 171, 179, 186, 190, 192, 193, 194, 197, 198]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 201 schedule 3781 (start 20) gridRef16x585 := runRef16x585

theorem grid : Lift.gate 201 13 20 frame split 46075
    (Carrier.stop 201 schedule gridRef16x585) = true := by decide +kernel

theorem entered : Lift.Entry rule 46075 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-16,-12,38,32⟩ 200 20 46075
    (Carrier.stop 201 schedule gridRef16x585) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 46075 ≤ 200 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 46075 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 198 [14, 30, 46, 62, 78, 94, 95, 96, 97, 104, 105, 106, 108, 109, 111, 116, 117, 118, 119, 127, 128, 130, 132, 135, 136, 137, 138, 140, 141, 142, 144, 145, 146, 147, 148, 150, 152, 153, 156, 157, 161, 162, 167, 170, 171, 179, 186, 190, 192, 193, 194, 197, 198]

theorem transferred : RawEntry witness split 46075 frame ∧ Lift.Compatible 14 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 46075 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 46075 (Lift.period 14) = turns split :=
  Lift.order (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=46075) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (46075+i)) 1212 (-2,-2) :=
  Lift.carried (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=46075) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 200 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 46075 frame ∧
      Highway (fun i => orbit v (46075+i)) (Lift.period 14) (twice frame.unit) :=
  Completion.every (B:=200) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref16x585
