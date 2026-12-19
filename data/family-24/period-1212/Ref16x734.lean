import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef16x734 193 0xf00000100200300000100000000100200000100200300000000100200300000000000000100200000100000100000000000100200000100200300000000000000100200000100200000000100000000100200300000000100200300000100000000000100200300400000000000100000000000000000000000100000000000100200000000100000000100000100000100200000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e 21 "" 16384 8116
#last_grid gridRef16x734 runRef16x734

namespace Ref16x734
def rule := Lift.literal 192 [14, 30, 46, 62, 78, 93, 94, 97, 99, 101, 102, 104, 105, 108, 109, 110, 112, 113, 114, 115, 116, 117, 118, 120, 121, 122, 127, 128, 129, 131, 135, 136, 140, 141, 143, 144, 147, 150, 151, 152, 153, 157, 160, 161, 162, 164, 166, 169, 170, 171, 172, 176, 177, 181, 184, 185, 187, 191]
def split : Second.Split 14 := ⟨3,9,14,8,3,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-15,-6),.south⟩
def schedule := 0xf00000100200300000100000000100200000100200300000000100200300000000000000100200000100000100000000000100200000100200300000000000000100200000100200000000100000000100200300000000100200300000100000000000100200300400000000000100000000000000000000000100000000000100200000000100000000100000100000100200000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e

theorem valid : Carrier.Law rule 193 schedule :=
  Lift.checked (k:=192) (rs:=[14, 30, 46, 62, 78, 93, 94, 97, 99, 101, 102, 104, 105, 108, 109, 110, 112, 113, 114, 115, 116, 117, 118, 120, 121, 122, 127, 128, 129, 131, 135, 136, 140, 141, 143, 144, 147, 150, 151, 152, 153, 157, 160, 161, 162, 164, 166, 169, 170, 171, 172, 176, 177, 181, 184, 185, 187, 191]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 14 rule :=
  Lift.compatible (k:=192) (rs:=[14, 30, 46, 62, 78, 93, 94, 97, 99, 101, 102, 104, 105, 108, 109, 110, 112, 113, 114, 115, 116, 117, 118, 120, 121, 122, 127, 128, 129, 131, 135, 136, 140, 141, 143, 144, 147, 150, 151, 152, 153, 157, 160, 161, 162, 164, 166, 169, 170, 171, 172, 176, 177, 181, 184, 185, 187, 191]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 193 schedule 8116 (start 21) gridRef16x734 := runRef16x734

theorem grid : Lift.gate 193 26 21 frame split 67501
    (Carrier.stop 193 schedule gridRef16x734) = true := by decide +kernel

theorem entered : Lift.Entry rule 67501 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-17,-20,40,41⟩ 192 21 67501
    (Carrier.stop 193 schedule gridRef16x734) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 67501 ≤ 192 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 67501 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 191 [14, 30, 46, 62, 78, 93, 94, 97, 99, 101, 102, 104, 105, 108, 109, 110, 112, 113, 114, 115, 116, 117, 118, 120, 121, 122, 127, 128, 129, 131, 135, 136, 140, 141, 143, 144, 147, 150, 151, 152, 153, 157, 160, 161, 162, 164, 166, 169, 170, 171, 172, 176, 177, 181, 184, 185, 187, 191]

theorem transferred : RawEntry witness split 67501 frame ∧ Lift.Compatible 14 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 67501 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 67501 (Lift.period 14) = turns split :=
  Lift.order (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=67501) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (67501+i)) 1212 (-2,-2) :=
  Lift.carried (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=67501) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 192 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 67501 frame ∧
      Highway (fun i => orbit v (67501+i)) (Lift.period 14) (twice frame.unit) :=
  Completion.every (B:=192) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref16x734
