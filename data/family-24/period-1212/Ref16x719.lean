import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef16x719 235 0xf01001101200000100000000100000100200000100200000100200300400500000100000100200000100200300000100200000000100200300000000100200300000100000100200300000000000000000000000100200300000000000100200000000100000000100200000000100200000100200300000000000100000000100200000000000000000100000000100200300400000100000000100000000100200000000000100200300000100200300000000000000000000000000100200000000000100200300400000000000000000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e 28 "" 16384 24435
#last_grid gridRef16x719 runRef16x719

namespace Ref16x719
def rule := Lift.literal 234 [14, 30, 46, 62, 78, 94, 95, 96, 97, 98, 99, 104, 105, 106, 109, 110, 111, 112, 113, 114, 115, 116, 120, 124, 125, 126, 129, 130, 132, 133, 135, 140, 141, 143, 144, 145, 146, 147, 150, 151, 153, 154, 155, 159, 162, 163, 166, 167, 169, 170, 173, 174, 175, 179, 180, 181, 182, 183, 184, 185, 189, 191, 195, 196, 200, 201, 204, 208, 211, 213, 219, 222, 225, 227, 228, 230]
def split : Second.Split 14 := ⟨8,4,0,3,8,14,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-7,31),.west⟩
def schedule := 0xf01001101200000100000000100000100200000100200000100200300400500000100000100200000100200300000100200000000100200300000000100200300000100000100200300000000000000000000000100200300000000000100200000000100000000100200000000100200000100200300000000000100000000100200000000000000000100000000100200300400000100000000100000000100200000000000100200300000100200300000000000000000000000000100200000000000100200300400000000000000000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e

theorem valid : Carrier.Law rule 235 schedule :=
  Lift.checked (k:=234) (rs:=[14, 30, 46, 62, 78, 94, 95, 96, 97, 98, 99, 104, 105, 106, 109, 110, 111, 112, 113, 114, 115, 116, 120, 124, 125, 126, 129, 130, 132, 133, 135, 140, 141, 143, 144, 145, 146, 147, 150, 151, 153, 154, 155, 159, 162, 163, 166, 167, 169, 170, 173, 174, 175, 179, 180, 181, 182, 183, 184, 185, 189, 191, 195, 196, 200, 201, 204, 208, 211, 213, 219, 222, 225, 227, 228, 230]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 14 rule :=
  Lift.compatible (k:=234) (rs:=[14, 30, 46, 62, 78, 94, 95, 96, 97, 98, 99, 104, 105, 106, 109, 110, 111, 112, 113, 114, 115, 116, 120, 124, 125, 126, 129, 130, 132, 133, 135, 140, 141, 143, 144, 145, 146, 147, 150, 151, 153, 154, 155, 159, 162, 163, 166, 167, 169, 170, 173, 174, 175, 179, 180, 181, 182, 183, 184, 185, 189, 191, 195, 196, 200, 201, 204, 208, 211, 213, 219, 222, 225, 227, 228, 230]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 235 schedule 24435 (start 28) gridRef16x719 := runRef16x719

theorem grid : Lift.gate 235 15 28 frame split 150770
    (Carrier.stop 235 schedule gridRef16x719) = true := by decide +kernel

theorem entered : Lift.Entry rule 150770 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-24,-18,52,53⟩ 234 28 150770
    (Carrier.stop 235 schedule gridRef16x719) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 150770 ≤ 234 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 150770 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 230 [14, 30, 46, 62, 78, 94, 95, 96, 97, 98, 99, 104, 105, 106, 109, 110, 111, 112, 113, 114, 115, 116, 120, 124, 125, 126, 129, 130, 132, 133, 135, 140, 141, 143, 144, 145, 146, 147, 150, 151, 153, 154, 155, 159, 162, 163, 166, 167, 169, 170, 173, 174, 175, 179, 180, 181, 182, 183, 184, 185, 189, 191, 195, 196, 200, 201, 204, 208, 211, 213, 219, 222, 225, 227, 228, 230]

theorem transferred : RawEntry witness split 150770 frame ∧ Lift.Compatible 14 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 150770 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 150770 (Lift.period 14) = turns split :=
  Lift.order (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=150770) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (150770+i)) 1212 (-2,2) :=
  Lift.carried (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=150770) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 234 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 150770 frame ∧
      Highway (fun i => orbit v (150770+i)) (Lift.period 14) (twice frame.unit) :=
  Completion.every (B:=234) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref16x719
