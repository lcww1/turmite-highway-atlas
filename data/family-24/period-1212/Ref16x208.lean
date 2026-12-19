import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef16x208 198 0xf01001100000000000100200300400500000100000100200000100000000100000000100200300000100000100000100200000100200000100200300400000100000000000000100200000100000100200000100200300400000000000100000000000000100200000100200000000100200300400500600000100000100000000000000000100200300000100200300400500600700000000000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e 22 "" 16384 5986
#last_grid gridRef16x208 runRef16x208

namespace Ref16x208
def rule := Lift.literal 197 [14, 30, 46, 62, 78, 94, 95, 96, 97, 105, 109, 110, 111, 112, 113, 115, 117, 124, 125, 128, 131, 132, 133, 134, 136, 137, 138, 143, 146, 148, 151, 152, 153, 154, 156, 161, 164, 167, 169, 171, 175, 176, 178, 179, 181, 184, 186, 192, 193, 194]
def split : Second.Split 14 := ⟨1,0,13,10,12,1,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-15,-16),.south⟩
def schedule := 0xf01001100000000000100200300400500000100000100200000100000000100000000100200300000100000100000100200000100200000100200300400000100000000000000100200000100000100200000100200300400000000000100000000000000100200000100200000000100200300400500600000100000100000000000000000100200300000100200300400500600700000000000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e

theorem valid : Carrier.Law rule 198 schedule :=
  Lift.checked (k:=197) (rs:=[14, 30, 46, 62, 78, 94, 95, 96, 97, 105, 109, 110, 111, 112, 113, 115, 117, 124, 125, 128, 131, 132, 133, 134, 136, 137, 138, 143, 146, 148, 151, 152, 153, 154, 156, 161, 164, 167, 169, 171, 175, 176, 178, 179, 181, 184, 186, 192, 193, 194]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 14 rule :=
  Lift.compatible (k:=197) (rs:=[14, 30, 46, 62, 78, 94, 95, 96, 97, 105, 109, 110, 111, 112, 113, 115, 117, 124, 125, 128, 131, 132, 133, 134, 136, 137, 138, 143, 146, 148, 151, 152, 153, 154, 156, 161, 164, 167, 169, 171, 175, 176, 178, 179, 181, 184, 186, 192, 193, 194]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 198 schedule 5986 (start 22) gridRef16x208 := runRef16x208

theorem grid : Lift.gate 198 13 22 frame split 62249
    (Carrier.stop 198 schedule gridRef16x208) = true := by decide +kernel

theorem entered : Lift.Entry rule 62249 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-18,-17,40,39⟩ 197 22 62249
    (Carrier.stop 198 schedule gridRef16x208) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 62249 ≤ 197 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 62249 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 194 [14, 30, 46, 62, 78, 94, 95, 96, 97, 105, 109, 110, 111, 112, 113, 115, 117, 124, 125, 128, 131, 132, 133, 134, 136, 137, 138, 143, 146, 148, 151, 152, 153, 154, 156, 161, 164, 167, 169, 171, 175, 176, 178, 179, 181, 184, 186, 192, 193, 194]

theorem transferred : RawEntry witness split 62249 frame ∧ Lift.Compatible 14 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 62249 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 62249 (Lift.period 14) = turns split :=
  Lift.order (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=62249) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (62249+i)) 1212 (-2,-2) :=
  Lift.carried (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=62249) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 197 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 62249 frame ∧
      Highway (fun i => orbit v (62249+i)) (Lift.period 14) (twice frame.unit) :=
  Completion.every (B:=197) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref16x208
