import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef16x239 241 0xf00000000100200000000000100000100200000000100000000100000000100200300000000000100000100200300000000000000000000100000100200000100200300000100000000100000000100200000000000100200000100200300000000100200000100000000000100200300400500000000000100000000100000000100200300400000000100200300400000100000100000100000000000100000100000000100200300400500000100200000000100200000000000100000100000100200000000000000000100200300000100200000000000000000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e 26 "" 16384 16367
#last_grid gridRef16x239 runRef16x239

namespace Ref16x239
def rule := Lift.literal 240 [14, 30, 46, 62, 78, 93, 94, 95, 96, 97, 98, 101, 105, 106, 107, 108, 109, 112, 114, 116, 117, 118, 121, 122, 125, 131, 132, 134, 136, 137, 138, 140, 142, 144, 149, 150, 155, 156, 158, 159, 161, 162, 163, 169, 170, 171, 173, 176, 177, 181, 184, 185, 186, 189, 190, 192, 193, 195, 199, 202, 204, 205, 206, 207, 208, 209, 213, 215, 216, 217, 221, 222, 224, 225, 227, 228, 231, 233, 234, 235, 238, 239]
def split : Second.Split 14 := ⟨1,2,14,10,10,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-4,-21),.south⟩
def schedule := 0xf00000000100200000000000100000100200000000100000000100000000100200300000000000100000100200300000000000000000000100000100200000100200300000100000000100000000100200000000000100200000100200300000000100200000100000000000100200300400500000000000100000000100000000100200300400000000100200300400000100000100000100000000000100000100000000100200300400500000100200000000100200000000000100000100000100200000000000000000100200300000100200000000000000000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e

theorem valid : Carrier.Law rule 241 schedule :=
  Lift.checked (k:=240) (rs:=[14, 30, 46, 62, 78, 93, 94, 95, 96, 97, 98, 101, 105, 106, 107, 108, 109, 112, 114, 116, 117, 118, 121, 122, 125, 131, 132, 134, 136, 137, 138, 140, 142, 144, 149, 150, 155, 156, 158, 159, 161, 162, 163, 169, 170, 171, 173, 176, 177, 181, 184, 185, 186, 189, 190, 192, 193, 195, 199, 202, 204, 205, 206, 207, 208, 209, 213, 215, 216, 217, 221, 222, 224, 225, 227, 228, 231, 233, 234, 235, 238, 239]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 14 rule :=
  Lift.compatible (k:=240) (rs:=[14, 30, 46, 62, 78, 93, 94, 95, 96, 97, 98, 101, 105, 106, 107, 108, 109, 112, 114, 116, 117, 118, 121, 122, 125, 131, 132, 134, 136, 137, 138, 140, 142, 144, 149, 150, 155, 156, 158, 159, 161, 162, 163, 169, 170, 171, 173, 176, 177, 181, 184, 185, 186, 189, 190, 192, 193, 195, 199, 202, 204, 205, 206, 207, 208, 209, 213, 215, 216, 217, 221, 222, 224, 225, 227, 228, 231, 233, 234, 235, 238, 239]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 241 schedule 16367 (start 26) gridRef16x239 := runRef16x239

theorem grid : Lift.gate 241 23 26 frame split 125639
    (Carrier.stop 241 schedule gridRef16x239) = true := by decide +kernel

theorem entered : Lift.Entry rule 125639 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-22,-32,53,55⟩ 240 26 125639
    (Carrier.stop 241 schedule gridRef16x239) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 125639 ≤ 240 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 125639 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 239 [14, 30, 46, 62, 78, 93, 94, 95, 96, 97, 98, 101, 105, 106, 107, 108, 109, 112, 114, 116, 117, 118, 121, 122, 125, 131, 132, 134, 136, 137, 138, 140, 142, 144, 149, 150, 155, 156, 158, 159, 161, 162, 163, 169, 170, 171, 173, 176, 177, 181, 184, 185, 186, 189, 190, 192, 193, 195, 199, 202, 204, 205, 206, 207, 208, 209, 213, 215, 216, 217, 221, 222, 224, 225, 227, 228, 231, 233, 234, 235, 238, 239]

theorem transferred : RawEntry witness split 125639 frame ∧ Lift.Compatible 14 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 125639 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 125639 (Lift.period 14) = turns split :=
  Lift.order (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=125639) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (125639+i)) 1212 (-2,-2) :=
  Lift.carried (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=125639) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 240 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 125639 frame ∧
      Highway (fun i => orbit v (125639+i)) (Lift.period 14) (twice frame.unit) :=
  Completion.every (B:=240) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref16x239
