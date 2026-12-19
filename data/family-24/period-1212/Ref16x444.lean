import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef16x444 224 0xf01000000100000100200300000000100000000000000000000100000000000100000000100000000100000100200000000000100000000000100000100200000100200300000100200300400500600000100000000000000100200300000100000000100000000000000100000100000000100000100000100200000000000100200300000000000100200300400000000000100000100200300000000100000100200300400500600700000100000000000000100200000000100200300000000000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e 23 "" 16384 11118
#last_grid gridRef16x444 runRef16x444

namespace Ref16x444
def rule := Lift.literal 223 [14, 30, 46, 62, 78, 93, 94, 95, 96, 100, 101, 104, 105, 106, 107, 109, 117, 119, 120, 124, 126, 127, 128, 133, 134, 135, 139, 140, 141, 144, 146, 148, 149, 151, 153, 154, 155, 156, 158, 159, 161, 165, 166, 167, 168, 170, 177, 181, 184, 186, 187, 188, 190, 191, 192, 195, 197, 198, 200, 201, 203, 204, 205, 207, 208, 209, 210, 211, 212, 214, 215, 219, 221]
def split : Second.Split 14 := ⟨2,3,9,9,9,5,rfl,rfl,rfl⟩
def frame : Frame := ⟨(19,3),.east⟩
def schedule := 0xf01000000100000100200300000000100000000000000000000100000000000100000000100000000100000100200000000000100000000000100000100200000100200300000100200300400500600000100000000000000100200300000100000000100000000000000100000100000000100000100000100200000000000100200300000000000100200300400000000000100000100200300000000100000100200300400500600700000100000000000000100200000000100200300000000000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e

theorem valid : Carrier.Law rule 224 schedule :=
  Lift.checked (k:=223) (rs:=[14, 30, 46, 62, 78, 93, 94, 95, 96, 100, 101, 104, 105, 106, 107, 109, 117, 119, 120, 124, 126, 127, 128, 133, 134, 135, 139, 140, 141, 144, 146, 148, 149, 151, 153, 154, 155, 156, 158, 159, 161, 165, 166, 167, 168, 170, 177, 181, 184, 186, 187, 188, 190, 191, 192, 195, 197, 198, 200, 201, 203, 204, 205, 207, 208, 209, 210, 211, 212, 214, 215, 219, 221]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 14 rule :=
  Lift.compatible (k:=223) (rs:=[14, 30, 46, 62, 78, 93, 94, 95, 96, 100, 101, 104, 105, 106, 107, 109, 117, 119, 120, 124, 126, 127, 128, 133, 134, 135, 139, 140, 141, 144, 146, 148, 149, 151, 153, 154, 155, 156, 158, 159, 161, 165, 166, 167, 168, 170, 177, 181, 184, 186, 187, 188, 190, 191, 192, 195, 197, 198, 200, 201, 203, 204, 205, 207, 208, 209, 210, 211, 212, 214, 215, 219, 221]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 224 schedule 11118 (start 23) gridRef16x444 := runRef16x444

theorem grid : Lift.gate 224 38 23 frame split 84638
    (Carrier.stop 224 schedule gridRef16x444) = true := by decide +kernel

theorem entered : Lift.Entry rule 84638 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-19,-23,40,46⟩ 223 23 84638
    (Carrier.stop 224 schedule gridRef16x444) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 84638 ≤ 223 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 84638 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 221 [14, 30, 46, 62, 78, 93, 94, 95, 96, 100, 101, 104, 105, 106, 107, 109, 117, 119, 120, 124, 126, 127, 128, 133, 134, 135, 139, 140, 141, 144, 146, 148, 149, 151, 153, 154, 155, 156, 158, 159, 161, 165, 166, 167, 168, 170, 177, 181, 184, 186, 187, 188, 190, 191, 192, 195, 197, 198, 200, 201, 203, 204, 205, 207, 208, 209, 210, 211, 212, 214, 215, 219, 221]

theorem transferred : RawEntry witness split 84638 frame ∧ Lift.Compatible 14 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 84638 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 84638 (Lift.period 14) = turns split :=
  Lift.order (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=84638) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (84638+i)) 1212 (2,-2) :=
  Lift.carried (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=84638) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 223 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 84638 frame ∧
      Highway (fun i => orbit v (84638+i)) (Lift.period 14) (twice frame.unit) :=
  Completion.every (B:=223) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref16x444
