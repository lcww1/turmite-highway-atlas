import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef16x449 187 0xf01001100000100200300400500000000000000000100200000000100000000100200300000100200300400000100000100000100000000100000100200000000000100000100200300400000000100000100000000000100000100200000100000000000100000000100200300000000000000100000000100200000100200300400000000000000000000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e 12 "" 16384 3115
#last_grid gridRef16x449 runRef16x449

namespace Ref16x449
def rule := Lift.literal 186 [14, 30, 46, 62, 78, 93, 94, 95, 96, 97, 98, 99, 104, 107, 108, 110, 111, 112, 113, 117, 118, 120, 121, 122, 124, 127, 129, 130, 131, 133, 135, 136, 141, 143, 144, 145, 148, 150, 151, 153, 155, 157, 162, 166, 167, 169, 170, 173, 174, 175, 176, 177, 183]
def split : Second.Split 14 := ⟨2,3,14,9,9,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(0,-17),.south⟩
def schedule := 0xf01001100000100200300400500000000000000000100200000000100000000100200300000100200300400000100000100000100000000100000100200000000000100000100200300400000000100000100000000000100000100200000100000000000100000000100200300000000000000100000000100200000100200300400000000000000000000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e

theorem valid : Carrier.Law rule 187 schedule :=
  Lift.checked (k:=186) (rs:=[14, 30, 46, 62, 78, 93, 94, 95, 96, 97, 98, 99, 104, 107, 108, 110, 111, 112, 113, 117, 118, 120, 121, 122, 124, 127, 129, 130, 131, 133, 135, 136, 141, 143, 144, 145, 148, 150, 151, 153, 155, 157, 162, 166, 167, 169, 170, 173, 174, 175, 176, 177, 183]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 14 rule :=
  Lift.compatible (k:=186) (rs:=[14, 30, 46, 62, 78, 93, 94, 95, 96, 97, 98, 99, 104, 107, 108, 110, 111, 112, 113, 117, 118, 120, 121, 122, 124, 127, 129, 130, 131, 133, 135, 136, 141, 143, 144, 145, 148, 150, 151, 153, 155, 157, 162, 166, 167, 169, 170, 173, 174, 175, 176, 177, 183]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 187 schedule 3115 (start 12) gridRef16x449 := runRef16x449

theorem grid : Lift.gate 187 13 12 frame split 35811
    (Carrier.stop 187 schedule gridRef16x449) = true := by decide +kernel

theorem entered : Lift.Entry rule 35811 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-8,-18,33,31⟩ 186 12 35811
    (Carrier.stop 187 schedule gridRef16x449) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 35811 ≤ 186 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 35811 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 183 [14, 30, 46, 62, 78, 93, 94, 95, 96, 97, 98, 99, 104, 107, 108, 110, 111, 112, 113, 117, 118, 120, 121, 122, 124, 127, 129, 130, 131, 133, 135, 136, 141, 143, 144, 145, 148, 150, 151, 153, 155, 157, 162, 166, 167, 169, 170, 173, 174, 175, 176, 177, 183]

theorem transferred : RawEntry witness split 35811 frame ∧ Lift.Compatible 14 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 35811 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 35811 (Lift.period 14) = turns split :=
  Lift.order (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=35811) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (35811+i)) 1212 (-2,-2) :=
  Lift.carried (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=35811) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 186 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 35811 frame ∧
      Highway (fun i => orbit v (35811+i)) (Lift.period 14) (twice frame.unit) :=
  Completion.every (B:=186) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref16x449
