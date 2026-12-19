import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef16x568 176 0xf00000100000100000100200300400000000000000000100200000100200000000000100000000100000100200000000000100000100200300400000000100000100000000000100000100200000100000000000100000000100200300000000000000100000000100200000100200300400000000000000000000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e 11 "" 16384 3044
#last_grid gridRef16x568 runRef16x568

namespace Ref16x568
def rule := Lift.literal 175 [14, 30, 46, 62, 78, 93, 94, 95, 96, 97, 98, 99, 104, 107, 108, 110, 111, 112, 113, 117, 118, 120, 121, 122, 124, 127, 129, 130, 131, 133, 135, 136, 141, 143, 144, 145, 148, 150, 151, 153, 154, 155, 158, 161, 162, 163, 164, 165, 170, 172, 174]
def split : Second.Split 14 := ⟨9,1,1,2,11,13,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-3,-20),.south⟩
def schedule := 0xf00000100000100000100200300400000000000000000100200000100200000000000100000000100000100200000000000100000100200300400000000100000100000000000100000100200000100000000000100000000100200300000000000000100000000100200000100200300400000000000000000000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e

theorem valid : Carrier.Law rule 176 schedule :=
  Lift.checked (k:=175) (rs:=[14, 30, 46, 62, 78, 93, 94, 95, 96, 97, 98, 99, 104, 107, 108, 110, 111, 112, 113, 117, 118, 120, 121, 122, 124, 127, 129, 130, 131, 133, 135, 136, 141, 143, 144, 145, 148, 150, 151, 153, 154, 155, 158, 161, 162, 163, 164, 165, 170, 172, 174]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 14 rule :=
  Lift.compatible (k:=175) (rs:=[14, 30, 46, 62, 78, 93, 94, 95, 96, 97, 98, 99, 104, 107, 108, 110, 111, 112, 113, 117, 118, 120, 121, 122, 124, 127, 129, 130, 131, 133, 135, 136, 141, 143, 144, 145, 148, 150, 151, 153, 154, 155, 158, 161, 162, 163, 164, 165, 170, 172, 174]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 176 schedule 3044 (start 11) gridRef16x568 := runRef16x568

theorem grid : Lift.gate 176 13 11 frame split 33165
    (Carrier.stop 176 schedule gridRef16x568) = true := by decide +kernel

theorem entered : Lift.Entry rule 33165 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-7,-21,26,34⟩ 175 11 33165
    (Carrier.stop 176 schedule gridRef16x568) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 33165 ≤ 175 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 33165 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 174 [14, 30, 46, 62, 78, 93, 94, 95, 96, 97, 98, 99, 104, 107, 108, 110, 111, 112, 113, 117, 118, 120, 121, 122, 124, 127, 129, 130, 131, 133, 135, 136, 141, 143, 144, 145, 148, 150, 151, 153, 154, 155, 158, 161, 162, 163, 164, 165, 170, 172, 174]

theorem transferred : RawEntry witness split 33165 frame ∧ Lift.Compatible 14 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 33165 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 33165 (Lift.period 14) = turns split :=
  Lift.order (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=33165) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (33165+i)) 1212 (-2,-2) :=
  Lift.carried (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=33165) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 175 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 33165 frame ∧
      Highway (fun i => orbit v (33165+i)) (Lift.period 14) (twice frame.unit) :=
  Completion.every (B:=175) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref16x568
