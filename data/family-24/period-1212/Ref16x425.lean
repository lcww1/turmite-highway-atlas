import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef16x425 242 0xf00000000100000000100200300400500000100000000000100000000100000100200000000000000000100200300000000000100200000000000100200300000100000000100200000100000100200000100000100200000000100000000000000000000100200300000000000100200300000000100000100000000100200000000000000100000100000000100000100000100200000000000100200300000000000100200300400000000000100000100200300000000100000100200300400500600700000100000000000000100200000000100200300000000000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e 35 "" 16384 18921
#last_grid gridRef16x425 runRef16x425

namespace Ref16x425
def rule := Lift.literal 241 [14, 30, 46, 62, 78, 93, 94, 95, 96, 100, 101, 104, 105, 106, 107, 109, 117, 119, 120, 124, 126, 127, 128, 133, 134, 135, 139, 140, 141, 144, 146, 148, 149, 151, 153, 154, 155, 156, 159, 160, 162, 164, 165, 169, 170, 171, 175, 176, 177, 178, 179, 180, 182, 183, 186, 188, 191, 193, 196, 197, 199, 203, 204, 205, 208, 209, 210, 214, 215, 216, 217, 218, 221, 223, 224, 226, 227, 228, 230, 236, 237, 239, 240]
def split : Second.Split 14 := ⟨2,2,5,9,10,9,rfl,rfl,rfl⟩
def frame : Frame := ⟨(20,2),.east⟩
def schedule := 0xf00000000100000000100200300400500000100000000000100000000100000100200000000000000000100200300000000000100200000000000100200300000100000000100200000100000100200000100000100200000000100000000000000000000100200300000000000100200300000000100000100000000100200000000000000100000100000000100000100000100200000000000100200300000000000100200300400000000000100000100200300000000100000100200300400500600700000100000000000000100200000000100200300000000000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e

theorem valid : Carrier.Law rule 242 schedule :=
  Lift.checked (k:=241) (rs:=[14, 30, 46, 62, 78, 93, 94, 95, 96, 100, 101, 104, 105, 106, 107, 109, 117, 119, 120, 124, 126, 127, 128, 133, 134, 135, 139, 140, 141, 144, 146, 148, 149, 151, 153, 154, 155, 156, 159, 160, 162, 164, 165, 169, 170, 171, 175, 176, 177, 178, 179, 180, 182, 183, 186, 188, 191, 193, 196, 197, 199, 203, 204, 205, 208, 209, 210, 214, 215, 216, 217, 218, 221, 223, 224, 226, 227, 228, 230, 236, 237, 239, 240]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 14 rule :=
  Lift.compatible (k:=241) (rs:=[14, 30, 46, 62, 78, 93, 94, 95, 96, 100, 101, 104, 105, 106, 107, 109, 117, 119, 120, 124, 126, 127, 128, 133, 134, 135, 139, 140, 141, 144, 146, 148, 149, 151, 153, 154, 155, 156, 159, 160, 162, 164, 165, 169, 170, 171, 175, 176, 177, 178, 179, 180, 182, 183, 186, 188, 191, 193, 196, 197, 199, 203, 204, 205, 208, 209, 210, 214, 215, 216, 217, 218, 221, 223, 224, 226, 227, 228, 230, 236, 237, 239, 240]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 242 schedule 18921 (start 35) gridRef16x425 := runRef16x425

theorem grid : Lift.gate 242 51 35 frame split 156560
    (Carrier.stop 242 schedule gridRef16x425) = true := by decide +kernel

theorem entered : Lift.Entry rule 156560 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-31,-37,56,70⟩ 241 35 156560
    (Carrier.stop 242 schedule gridRef16x425) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 156560 ≤ 241 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 156560 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 240 [14, 30, 46, 62, 78, 93, 94, 95, 96, 100, 101, 104, 105, 106, 107, 109, 117, 119, 120, 124, 126, 127, 128, 133, 134, 135, 139, 140, 141, 144, 146, 148, 149, 151, 153, 154, 155, 156, 159, 160, 162, 164, 165, 169, 170, 171, 175, 176, 177, 178, 179, 180, 182, 183, 186, 188, 191, 193, 196, 197, 199, 203, 204, 205, 208, 209, 210, 214, 215, 216, 217, 218, 221, 223, 224, 226, 227, 228, 230, 236, 237, 239, 240]

theorem transferred : RawEntry witness split 156560 frame ∧ Lift.Compatible 14 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 156560 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 156560 (Lift.period 14) = turns split :=
  Lift.order (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=156560) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (156560+i)) 1212 (2,-2) :=
  Lift.carried (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=156560) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 241 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 156560 frame ∧
      Highway (fun i => orbit v (156560+i)) (Lift.period 14) (twice frame.unit) :=
  Completion.every (B:=241) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref16x425
