import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef16x062 242 0xf01000000000100000100200000000100200000100200300000100200300000000000100200000100000000000100200300400000100200300000000100000000000100000000100200300000100000100000000100000000000100200300000000000000000000100200300000100200300400500000100200300400000000000000000000100000100000000100000100000100200000000000100200300000000000100200300400000000000100000100200300000000100000100200300400500600700000100000000000000100200000000100200300000000000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e 26 "" 16384 14893
#last_grid gridRef16x062 runRef16x062

namespace Ref16x062
def rule := Lift.literal 241 [14, 30, 46, 62, 78, 93, 94, 95, 96, 100, 101, 104, 105, 106, 107, 109, 117, 119, 120, 124, 126, 127, 128, 133, 134, 135, 139, 140, 141, 144, 146, 148, 149, 151, 153, 154, 155, 156, 157, 158, 163, 169, 173, 174, 175, 176, 177, 178, 182, 183, 184, 186, 187, 189, 191, 195, 196, 198, 199, 200, 202, 203, 207, 212, 213, 214, 216, 219, 220, 221, 225, 229, 232, 233, 236, 238, 239]
def split : Second.Split 14 := ⟨0,4,2,11,8,12,rfl,rfl,rfl⟩
def frame : Frame := ⟨(20,2),.east⟩
def schedule := 0xf01000000000100000100200000000100200000100200300000100200300000000000100200000100000000000100200300400000100200300000000100000000000100000000100200300000100000100000000100000000000100200300000000000000000000100200300000100200300400500000100200300400000000000000000000100000100000000100000100000100200000000000100200300000000000100200300400000000000100000100200300000000100000100200300400500600700000100000000000000100200000000100200300000000000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e

theorem valid : Carrier.Law rule 242 schedule :=
  Lift.checked (k:=241) (rs:=[14, 30, 46, 62, 78, 93, 94, 95, 96, 100, 101, 104, 105, 106, 107, 109, 117, 119, 120, 124, 126, 127, 128, 133, 134, 135, 139, 140, 141, 144, 146, 148, 149, 151, 153, 154, 155, 156, 157, 158, 163, 169, 173, 174, 175, 176, 177, 178, 182, 183, 184, 186, 187, 189, 191, 195, 196, 198, 199, 200, 202, 203, 207, 212, 213, 214, 216, 219, 220, 221, 225, 229, 232, 233, 236, 238, 239]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 14 rule :=
  Lift.compatible (k:=241) (rs:=[14, 30, 46, 62, 78, 93, 94, 95, 96, 100, 101, 104, 105, 106, 107, 109, 117, 119, 120, 124, 126, 127, 128, 133, 134, 135, 139, 140, 141, 144, 146, 148, 149, 151, 153, 154, 155, 156, 157, 158, 163, 169, 173, 174, 175, 176, 177, 178, 182, 183, 184, 186, 187, 189, 191, 195, 196, 198, 199, 200, 202, 203, 207, 212, 213, 214, 216, 219, 220, 221, 225, 229, 232, 233, 236, 238, 239]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 242 schedule 14893 (start 26) gridRef16x062 := runRef16x062

theorem grid : Lift.gate 242 36 26 frame split 117652
    (Carrier.stop 242 schedule gridRef16x062) = true := by decide +kernel

theorem entered : Lift.Entry rule 117652 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-22,-22,44,52⟩ 241 26 117652
    (Carrier.stop 242 schedule gridRef16x062) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 117652 ≤ 241 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 117652 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 239 [14, 30, 46, 62, 78, 93, 94, 95, 96, 100, 101, 104, 105, 106, 107, 109, 117, 119, 120, 124, 126, 127, 128, 133, 134, 135, 139, 140, 141, 144, 146, 148, 149, 151, 153, 154, 155, 156, 157, 158, 163, 169, 173, 174, 175, 176, 177, 178, 182, 183, 184, 186, 187, 189, 191, 195, 196, 198, 199, 200, 202, 203, 207, 212, 213, 214, 216, 219, 220, 221, 225, 229, 232, 233, 236, 238, 239]

theorem transferred : RawEntry witness split 117652 frame ∧ Lift.Compatible 14 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 117652 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 117652 (Lift.period 14) = turns split :=
  Lift.order (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=117652) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (117652+i)) 1212 (2,-2) :=
  Lift.carried (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=117652) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 241 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 117652 frame ∧
      Highway (fun i => orbit v (117652+i)) (Lift.period 14) (twice frame.unit) :=
  Completion.every (B:=241) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref16x062
