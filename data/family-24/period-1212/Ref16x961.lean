import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef16x961 230 0xf01001101201301400000100000100200300400500000000100200300400000000100000000000100200000000100000100200000000000100200300000100200000100000100200000100000000000100000100200300000100000100000100000000100200000000000000100000100200000000100200000100200000100000100200000100200300000000000100000000100000000000100000100200000100200300400500000000000000000000100000000100200000000100000100000100200000000100200000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e 16 "" 16384 11418
#last_grid gridRef16x961 runRef16x961

namespace Ref16x961
def rule := Lift.literal 229 [14, 30, 46, 62, 78, 93, 94, 97, 98, 101, 103, 105, 106, 109, 110, 112, 113, 114, 115, 116, 117, 123, 126, 128, 129, 130, 132, 133, 135, 136, 137, 141, 144, 146, 149, 152, 153, 156, 158, 159, 160, 161, 164, 165, 167, 169, 171, 175, 177, 178, 179, 181, 184, 186, 189, 193, 194, 195, 198, 200, 201, 204, 205, 206, 208, 209, 214, 215, 221, 223]
def split : Second.Split 14 := ⟨7,0,13,4,12,1,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-7,-12),.south⟩
def schedule := 0xf01001101201301400000100000100200300400500000000100200300400000000100000000000100200000000100000100200000000000100200300000100200000100000100200000100000000000100000100200300000100000100000100000000100200000000000000100000100200000000100200000100200000100000100200000100200300000000000100000000100000000000100000100200000100200300400500000000000000000000100000000100200000000100000100000100200000000100200000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e

theorem valid : Carrier.Law rule 230 schedule :=
  Lift.checked (k:=229) (rs:=[14, 30, 46, 62, 78, 93, 94, 97, 98, 101, 103, 105, 106, 109, 110, 112, 113, 114, 115, 116, 117, 123, 126, 128, 129, 130, 132, 133, 135, 136, 137, 141, 144, 146, 149, 152, 153, 156, 158, 159, 160, 161, 164, 165, 167, 169, 171, 175, 177, 178, 179, 181, 184, 186, 189, 193, 194, 195, 198, 200, 201, 204, 205, 206, 208, 209, 214, 215, 221, 223]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 14 rule :=
  Lift.compatible (k:=229) (rs:=[14, 30, 46, 62, 78, 93, 94, 97, 98, 101, 103, 105, 106, 109, 110, 112, 113, 114, 115, 116, 117, 123, 126, 128, 129, 130, 132, 133, 135, 136, 137, 141, 144, 146, 149, 152, 153, 156, 158, 159, 160, 161, 164, 165, 167, 169, 171, 175, 177, 178, 179, 181, 184, 186, 189, 193, 194, 195, 198, 200, 201, 204, 205, 206, 208, 209, 214, 215, 221, 223]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 230 schedule 11418 (start 16) gridRef16x961 := runRef16x961

theorem grid : Lift.gate 230 16 16 frame split 75325
    (Carrier.stop 230 schedule gridRef16x961) = true := by decide +kernel

theorem entered : Lift.Entry rule 75325 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-12,-16,34,43⟩ 229 16 75325
    (Carrier.stop 230 schedule gridRef16x961) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 75325 ≤ 229 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 75325 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 223 [14, 30, 46, 62, 78, 93, 94, 97, 98, 101, 103, 105, 106, 109, 110, 112, 113, 114, 115, 116, 117, 123, 126, 128, 129, 130, 132, 133, 135, 136, 137, 141, 144, 146, 149, 152, 153, 156, 158, 159, 160, 161, 164, 165, 167, 169, 171, 175, 177, 178, 179, 181, 184, 186, 189, 193, 194, 195, 198, 200, 201, 204, 205, 206, 208, 209, 214, 215, 221, 223]

theorem transferred : RawEntry witness split 75325 frame ∧ Lift.Compatible 14 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 75325 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 75325 (Lift.period 14) = turns split :=
  Lift.order (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=75325) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (75325+i)) 1212 (-2,-2) :=
  Lift.carried (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=75325) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 229 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 75325 frame ∧
      Highway (fun i => orbit v (75325+i)) (Lift.period 14) (twice frame.unit) :=
  Completion.every (B:=229) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref16x961
