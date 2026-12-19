import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef16x704 210 0xf01001101200000100000000100000000100000000100000000000000000100200300000100200000000100000100200300000100000000100000000000100200000100200000100000100200000000000000000100200000000000000000100000000100000100200000000100200300000100200300000000100000000100200300400500600000000100000000100200000000100200000000100000000100200300400000000000100000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e 31 "" 16384 7547
#last_grid gridRef16x704 runRef16x704

namespace Ref16x704
def rule := Lift.literal 209 [14, 30, 46, 62, 78, 94, 95, 97, 98, 99, 104, 105, 107, 108, 111, 112, 115, 116, 118, 119, 126, 127, 129, 130, 134, 138, 139, 142, 144, 145, 147, 148, 149, 150, 151, 154, 155, 156, 157, 158, 161, 163, 166, 169, 170, 171, 173, 174, 176, 180, 182, 183, 186, 190, 191, 192, 193, 194, 196, 197, 199, 200, 202, 203, 205]
def split : Second.Split 14 := ⟨8,5,0,3,7,14,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-24,-11),.south⟩
def schedule := 0xf01001101200000100000000100000000100000000100000000000000000100200300000100200000000100000100200300000100000000100000000000100200000100200000100000100200000000000000000100200000000000000000100000000100000100200000000100200300000100200300000000100000000100200300400500600000000100000000100200000000100200000000100000000100200300400000000000100000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e

theorem valid : Carrier.Law rule 210 schedule :=
  Lift.checked (k:=209) (rs:=[14, 30, 46, 62, 78, 94, 95, 97, 98, 99, 104, 105, 107, 108, 111, 112, 115, 116, 118, 119, 126, 127, 129, 130, 134, 138, 139, 142, 144, 145, 147, 148, 149, 150, 151, 154, 155, 156, 157, 158, 161, 163, 166, 169, 170, 171, 173, 174, 176, 180, 182, 183, 186, 190, 191, 192, 193, 194, 196, 197, 199, 200, 202, 203, 205]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 14 rule :=
  Lift.compatible (k:=209) (rs:=[14, 30, 46, 62, 78, 94, 95, 97, 98, 99, 104, 105, 107, 108, 111, 112, 115, 116, 118, 119, 126, 127, 129, 130, 134, 138, 139, 142, 144, 145, 147, 148, 149, 150, 151, 154, 155, 156, 157, 158, 161, 163, 166, 169, 170, 171, 173, 174, 176, 180, 182, 183, 186, 190, 191, 192, 193, 194, 196, 197, 199, 200, 202, 203, 205]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 210 schedule 7547 (start 31) gridRef16x704 := runRef16x704

theorem grid : Lift.gate 210 25 31 frame split 77151
    (Carrier.stop 210 schedule gridRef16x704) = true := by decide +kernel

theorem entered : Lift.Entry rule 77151 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-27,-24,45,42⟩ 209 31 77151
    (Carrier.stop 210 schedule gridRef16x704) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 77151 ≤ 209 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 77151 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 205 [14, 30, 46, 62, 78, 94, 95, 97, 98, 99, 104, 105, 107, 108, 111, 112, 115, 116, 118, 119, 126, 127, 129, 130, 134, 138, 139, 142, 144, 145, 147, 148, 149, 150, 151, 154, 155, 156, 157, 158, 161, 163, 166, 169, 170, 171, 173, 174, 176, 180, 182, 183, 186, 190, 191, 192, 193, 194, 196, 197, 199, 200, 202, 203, 205]

theorem transferred : RawEntry witness split 77151 frame ∧ Lift.Compatible 14 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 77151 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 77151 (Lift.period 14) = turns split :=
  Lift.order (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=77151) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (77151+i)) 1212 (-2,-2) :=
  Lift.carried (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=77151) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 209 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 77151 frame ∧
      Highway (fun i => orbit v (77151+i)) (Lift.period 14) (twice frame.unit) :=
  Completion.every (B:=209) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref16x704
