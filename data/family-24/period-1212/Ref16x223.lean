import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef16x223 221 0xf01000000000000000000000000000000000100000100000100200000100000100200000100000100200000000000000100200000100000000100000000000100200300400000000100200300000100000100000000100200000000000000100000100200000000100200000100200000100000100200000100200300000000000100000000100000000000100000100200000100200300400500000000000000000000100000000100200000000100000100000100200000000100200000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e 16 "" 16384 9038
#last_grid gridRef16x223 runRef16x223

namespace Ref16x223
def rule := Lift.literal 220 [14, 30, 46, 62, 78, 93, 94, 97, 98, 101, 103, 105, 106, 109, 110, 112, 113, 114, 115, 116, 117, 123, 126, 128, 129, 130, 132, 133, 135, 136, 137, 141, 144, 146, 149, 152, 153, 156, 158, 159, 160, 161, 164, 165, 167, 169, 173, 174, 179, 180, 181, 183, 184, 186, 189, 190, 191, 192, 195, 197, 200, 202, 205, 207, 209, 210, 211, 212, 213, 214, 215, 216, 217, 218]
def split : Second.Split 14 := ⟨1,1,13,10,11,1,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-7,-12),.south⟩
def schedule := 0xf01000000000000000000000000000000000100000100000100200000100000100200000100000100200000000000000100200000100000000100000000000100200300400000000100200300000100000100000000100200000000000000100000100200000000100200000100200000100000100200000100200300000000000100000000100000000000100000100200000100200300400500000000000000000000100000000100200000000100000100000100200000000100200000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e

theorem valid : Carrier.Law rule 221 schedule :=
  Lift.checked (k:=220) (rs:=[14, 30, 46, 62, 78, 93, 94, 97, 98, 101, 103, 105, 106, 109, 110, 112, 113, 114, 115, 116, 117, 123, 126, 128, 129, 130, 132, 133, 135, 136, 137, 141, 144, 146, 149, 152, 153, 156, 158, 159, 160, 161, 164, 165, 167, 169, 173, 174, 179, 180, 181, 183, 184, 186, 189, 190, 191, 192, 195, 197, 200, 202, 205, 207, 209, 210, 211, 212, 213, 214, 215, 216, 217, 218]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 14 rule :=
  Lift.compatible (k:=220) (rs:=[14, 30, 46, 62, 78, 93, 94, 97, 98, 101, 103, 105, 106, 109, 110, 112, 113, 114, 115, 116, 117, 123, 126, 128, 129, 130, 132, 133, 135, 136, 137, 141, 144, 146, 149, 152, 153, 156, 158, 159, 160, 161, 164, 165, 167, 169, 173, 174, 179, 180, 181, 183, 184, 186, 189, 190, 191, 192, 195, 197, 200, 202, 205, 207, 209, 210, 211, 212, 213, 214, 215, 216, 217, 218]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 221 schedule 9038 (start 16) gridRef16x223 := runRef16x223

theorem grid : Lift.gate 221 15 16 frame split 67549
    (Carrier.stop 221 schedule gridRef16x223) = true := by decide +kernel

theorem entered : Lift.Entry rule 67549 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-12,-15,31,42⟩ 220 16 67549
    (Carrier.stop 221 schedule gridRef16x223) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 67549 ≤ 220 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 67549 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 218 [14, 30, 46, 62, 78, 93, 94, 97, 98, 101, 103, 105, 106, 109, 110, 112, 113, 114, 115, 116, 117, 123, 126, 128, 129, 130, 132, 133, 135, 136, 137, 141, 144, 146, 149, 152, 153, 156, 158, 159, 160, 161, 164, 165, 167, 169, 173, 174, 179, 180, 181, 183, 184, 186, 189, 190, 191, 192, 195, 197, 200, 202, 205, 207, 209, 210, 211, 212, 213, 214, 215, 216, 217, 218]

theorem transferred : RawEntry witness split 67549 frame ∧ Lift.Compatible 14 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 67549 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 67549 (Lift.period 14) = turns split :=
  Lift.order (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=67549) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (67549+i)) 1212 (-2,-2) :=
  Lift.carried (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=67549) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 220 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 67549 frame ∧
      Highway (fun i => orbit v (67549+i)) (Lift.period 14) (twice frame.unit) :=
  Completion.every (B:=220) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref16x223
