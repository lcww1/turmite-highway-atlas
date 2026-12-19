import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef16x432 237 0xf01001100000000100000100000100000100200000000100000100000100000000000100000100000100000000000100200300400500600700000100200000100200000000000000100000000000100200300400000000100200300400000000100000000000000000100000000100200000000000000100000100200000000100200000100200000100000100200000100200300000000000100000000100000000000100000100200000100200300400500000000000000000000100000000100200000000100000100000100200000000100200000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e 19 "" 16384 10241
#last_grid gridRef16x432 runRef16x432

namespace Ref16x432
def rule := Lift.literal 236 [14, 30, 46, 62, 78, 93, 94, 97, 98, 101, 103, 105, 106, 109, 110, 112, 113, 114, 115, 116, 117, 123, 126, 128, 129, 130, 132, 133, 135, 136, 137, 141, 144, 146, 149, 152, 153, 156, 158, 159, 160, 161, 164, 165, 167, 168, 169, 170, 171, 173, 174, 179, 180, 185, 186, 187, 189, 190, 191, 192, 195, 198, 206, 207, 208, 210, 212, 214, 215, 216, 218, 220, 222, 223, 226, 228, 230, 232, 233]
def split : Second.Split 14 := ⟨9,10,2,2,2,12,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-8,-13),.south⟩
def schedule := 0xf01001100000000100000100000100000100200000000100000100000100000000000100000100000100000000000100200300400500600700000100200000100200000000000000100000000000100200300400000000100200300400000000100000000000000000100000000100200000000000000100000100200000000100200000100200000100000100200000100200300000000000100000000100000000000100000100200000100200300400500000000000000000000100000000100200000000100000100000100200000000100200000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e

theorem valid : Carrier.Law rule 237 schedule :=
  Lift.checked (k:=236) (rs:=[14, 30, 46, 62, 78, 93, 94, 97, 98, 101, 103, 105, 106, 109, 110, 112, 113, 114, 115, 116, 117, 123, 126, 128, 129, 130, 132, 133, 135, 136, 137, 141, 144, 146, 149, 152, 153, 156, 158, 159, 160, 161, 164, 165, 167, 168, 169, 170, 171, 173, 174, 179, 180, 185, 186, 187, 189, 190, 191, 192, 195, 198, 206, 207, 208, 210, 212, 214, 215, 216, 218, 220, 222, 223, 226, 228, 230, 232, 233]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 14 rule :=
  Lift.compatible (k:=236) (rs:=[14, 30, 46, 62, 78, 93, 94, 97, 98, 101, 103, 105, 106, 109, 110, 112, 113, 114, 115, 116, 117, 123, 126, 128, 129, 130, 132, 133, 135, 136, 137, 141, 144, 146, 149, 152, 153, 156, 158, 159, 160, 161, 164, 165, 167, 168, 169, 170, 171, 173, 174, 179, 180, 185, 186, 187, 189, 190, 191, 192, 195, 198, 206, 207, 208, 210, 212, 214, 215, 216, 218, 220, 222, 223, 226, 228, 230, 232, 233]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 237 schedule 10241 (start 19) gridRef16x432 := runRef16x432

theorem grid : Lift.gate 237 13 19 frame split 67895
    (Carrier.stop 237 schedule gridRef16x432) = true := by decide +kernel

theorem entered : Lift.Entry rule 67895 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-15,-14,32,37⟩ 236 19 67895
    (Carrier.stop 237 schedule gridRef16x432) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 67895 ≤ 236 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 67895 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 233 [14, 30, 46, 62, 78, 93, 94, 97, 98, 101, 103, 105, 106, 109, 110, 112, 113, 114, 115, 116, 117, 123, 126, 128, 129, 130, 132, 133, 135, 136, 137, 141, 144, 146, 149, 152, 153, 156, 158, 159, 160, 161, 164, 165, 167, 168, 169, 170, 171, 173, 174, 179, 180, 185, 186, 187, 189, 190, 191, 192, 195, 198, 206, 207, 208, 210, 212, 214, 215, 216, 218, 220, 222, 223, 226, 228, 230, 232, 233]

theorem transferred : RawEntry witness split 67895 frame ∧ Lift.Compatible 14 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 67895 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 67895 (Lift.period 14) = turns split :=
  Lift.order (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=67895) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (67895+i)) 1212 (-2,-2) :=
  Lift.carried (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=67895) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 236 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 67895 frame ∧
      Highway (fun i => orbit v (67895+i)) (Lift.period 14) (twice frame.unit) :=
  Completion.every (B:=236) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref16x432
