import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef16x747 245 0xf01000000100000000100200300000100200000100000100200000000100200300000000100000100200300400000000100000000100200300000100000100000000100000000100200300400000100200000000000000000000000000100200000100000100000000000000100200000000000000100000000100200000000100000100200000100200300000000100200300400500000000100200000000100200300000100000100000000000100200000100000100000000000000000100200000000100000000000000100000000000100000000100000100000000000100200300400500600700800900a00b00c00d00e00f01001100000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e 31 "" 16384 24711
#last_grid gridRef16x747 runRef16x747

namespace Ref16x747
def rule := Lift.literal 244 [14, 30, 46, 62, 78, 96, 97, 98, 100, 102, 103, 105, 106, 107, 109, 110, 111, 112, 114, 115, 118, 119, 120, 121, 122, 124, 126, 129, 130, 131, 133, 135, 139, 140, 143, 144, 150, 151, 155, 158, 160, 161, 164, 165, 167, 168, 169, 170, 173, 174, 175, 176, 178, 180, 183, 184, 185, 186, 187, 188, 189, 190, 193, 198, 199, 201, 202, 204, 206, 210, 211, 213, 214, 219, 221, 222, 226, 227, 230, 232, 235, 239, 240, 242]
def split : Second.Split 14 := ⟨3,10,12,8,2,2,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-13,33),.west⟩
def schedule := 0xf01000000100000000100200300000100200000100000100200000000100200300000000100000100200300400000000100000000100200300000100000100000000100000000100200300400000100200000000000000000000000000100200000100000100000000000000100200000000000000100000000100200000000100000100200000100200300000000100200300400500000000100200000000100200300000100000100000000000100200000100000100000000000000000100200000000100000000000000100000000000100000000100000100000000000100200300400500600700800900a00b00c00d00e00f01001100000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e

theorem valid : Carrier.Law rule 245 schedule :=
  Lift.checked (k:=244) (rs:=[14, 30, 46, 62, 78, 96, 97, 98, 100, 102, 103, 105, 106, 107, 109, 110, 111, 112, 114, 115, 118, 119, 120, 121, 122, 124, 126, 129, 130, 131, 133, 135, 139, 140, 143, 144, 150, 151, 155, 158, 160, 161, 164, 165, 167, 168, 169, 170, 173, 174, 175, 176, 178, 180, 183, 184, 185, 186, 187, 188, 189, 190, 193, 198, 199, 201, 202, 204, 206, 210, 211, 213, 214, 219, 221, 222, 226, 227, 230, 232, 235, 239, 240, 242]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 14 rule :=
  Lift.compatible (k:=244) (rs:=[14, 30, 46, 62, 78, 96, 97, 98, 100, 102, 103, 105, 106, 107, 109, 110, 111, 112, 114, 115, 118, 119, 120, 121, 122, 124, 126, 129, 130, 131, 133, 135, 139, 140, 143, 144, 150, 151, 155, 158, 160, 161, 164, 165, 167, 168, 169, 170, 173, 174, 175, 176, 178, 180, 183, 184, 185, 186, 187, 188, 189, 190, 193, 198, 199, 201, 202, 204, 206, 210, 211, 213, 214, 219, 221, 222, 226, 227, 230, 232, 235, 239, 240, 242]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 245 schedule 24711 (start 31) gridRef16x747 := runRef16x747

theorem grid : Lift.gate 245 15 31 frame split 166450
    (Carrier.stop 245 schedule gridRef16x747) = true := by decide +kernel

theorem entered : Lift.Entry rule 166450 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-27,-25,53,62⟩ 244 31 166450
    (Carrier.stop 245 schedule gridRef16x747) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 166450 ≤ 244 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 166450 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 242 [14, 30, 46, 62, 78, 96, 97, 98, 100, 102, 103, 105, 106, 107, 109, 110, 111, 112, 114, 115, 118, 119, 120, 121, 122, 124, 126, 129, 130, 131, 133, 135, 139, 140, 143, 144, 150, 151, 155, 158, 160, 161, 164, 165, 167, 168, 169, 170, 173, 174, 175, 176, 178, 180, 183, 184, 185, 186, 187, 188, 189, 190, 193, 198, 199, 201, 202, 204, 206, 210, 211, 213, 214, 219, 221, 222, 226, 227, 230, 232, 235, 239, 240, 242]

theorem transferred : RawEntry witness split 166450 frame ∧ Lift.Compatible 14 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 166450 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 166450 (Lift.period 14) = turns split :=
  Lift.order (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=166450) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (166450+i)) 1212 (-2,2) :=
  Lift.carried (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=166450) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 244 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 166450 frame ∧
      Highway (fun i => orbit v (166450+i)) (Lift.period 14) (twice frame.unit) :=
  Completion.every (B:=244) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref16x747
