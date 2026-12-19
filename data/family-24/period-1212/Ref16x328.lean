import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef16x328 210 0xf01001101201301401501601701801900000100200000100000000000000000000100000100000100200000100200000000000100200000000000100000100000100000000100200000000000000100000100200000000100200000100200000100000100200000100200300000000000100000000100000000000100000100200000100200300400500000000000000000000100000000100200000000100000100000100200000000100200000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e 19 "" 16384 9514
#last_grid gridRef16x328 runRef16x328

namespace Ref16x328
def rule := Lift.literal 209 [14, 30, 46, 62, 78, 93, 94, 97, 98, 101, 103, 105, 106, 109, 110, 112, 113, 114, 115, 116, 117, 123, 126, 128, 129, 130, 132, 133, 135, 136, 137, 141, 144, 146, 149, 152, 153, 156, 158, 159, 160, 161, 164, 165, 167, 169, 171, 172, 173, 176, 177, 178, 181, 184, 186, 188, 189, 190, 191, 192, 193, 195, 198]
def split : Second.Split 14 := ⟨1,8,13,10,4,1,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-7,-12),.south⟩
def schedule := 0xf01001101201301401501601701801900000100200000100000000000000000000100000100000100200000100200000000000100200000000000100000100000100000000100200000000000000100000100200000000100200000100200000100000100200000100200300000000000100000000100000000000100000100200000100200300400500000000000000000000100000000100200000000100000100000100200000000100200000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e

theorem valid : Carrier.Law rule 210 schedule :=
  Lift.checked (k:=209) (rs:=[14, 30, 46, 62, 78, 93, 94, 97, 98, 101, 103, 105, 106, 109, 110, 112, 113, 114, 115, 116, 117, 123, 126, 128, 129, 130, 132, 133, 135, 136, 137, 141, 144, 146, 149, 152, 153, 156, 158, 159, 160, 161, 164, 165, 167, 169, 171, 172, 173, 176, 177, 178, 181, 184, 186, 188, 189, 190, 191, 192, 193, 195, 198]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 14 rule :=
  Lift.compatible (k:=209) (rs:=[14, 30, 46, 62, 78, 93, 94, 97, 98, 101, 103, 105, 106, 109, 110, 112, 113, 114, 115, 116, 117, 123, 126, 128, 129, 130, 132, 133, 135, 136, 137, 141, 144, 146, 149, 152, 153, 156, 158, 159, 160, 161, 164, 165, 167, 169, 171, 172, 173, 176, 177, 178, 181, 184, 186, 188, 189, 190, 191, 192, 193, 195, 198]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 210 schedule 9514 (start 19) gridRef16x328 := runRef16x328

theorem grid : Lift.gate 210 13 19 frame split 72509
    (Carrier.stop 210 schedule gridRef16x328) = true := by decide +kernel

theorem entered : Lift.Entry rule 72509 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-15,-13,42,39⟩ 209 19 72509
    (Carrier.stop 210 schedule gridRef16x328) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 72509 ≤ 209 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 72509 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 198 [14, 30, 46, 62, 78, 93, 94, 97, 98, 101, 103, 105, 106, 109, 110, 112, 113, 114, 115, 116, 117, 123, 126, 128, 129, 130, 132, 133, 135, 136, 137, 141, 144, 146, 149, 152, 153, 156, 158, 159, 160, 161, 164, 165, 167, 169, 171, 172, 173, 176, 177, 178, 181, 184, 186, 188, 189, 190, 191, 192, 193, 195, 198]

theorem transferred : RawEntry witness split 72509 frame ∧ Lift.Compatible 14 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 72509 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 72509 (Lift.period 14) = turns split :=
  Lift.order (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=72509) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (72509+i)) 1212 (-2,-2) :=
  Lift.carried (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=72509) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 209 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 72509 frame ∧
      Highway (fun i => orbit v (72509+i)) (Lift.period 14) (twice frame.unit) :=
  Completion.every (B:=209) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref16x328
