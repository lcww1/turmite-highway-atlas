import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef16x688 248 0xf01000000000100200300400500000100000100200300400500000100000000000000000000000000100000000000100000100000000100200300000000100200000000000100200000100200300400000000000100000000000000000100000000000000000000000100000100200300400500600700800900a00b00c00d00e00f00000100000100000100000000000000100000000000100200000000100200300400500600700000000000000000100000100000000000000000000100000000100000000100000100000000100000000000000100200000000100200300000100000100000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e 20 "" 16384 10274
#last_grid gridRef16x688 runRef16x688

namespace Ref16x688
def rule := Lift.literal 247 [14, 30, 46, 62, 78, 94, 96, 98, 102, 103, 106, 107, 108, 109, 111, 112, 114, 116, 117, 119, 120, 122, 123, 124, 125, 126, 127, 129, 131, 132, 133, 134, 135, 143, 144, 147, 148, 149, 151, 152, 153, 154, 156, 158, 160, 176, 178, 179, 180, 181, 182, 183, 184, 186, 187, 188, 189, 190, 192, 193, 194, 199, 202, 203, 204, 207, 208, 212, 213, 215, 217, 218, 219, 221, 222, 223, 224, 225, 226, 227, 228, 230, 236, 238, 244, 245]
def split : Second.Split 14 := ⟨3,6,13,8,6,1,rfl,rfl,rfl⟩
def frame : Frame := ⟨(7,-13),.east⟩
def schedule := 0xf01000000000100200300400500000100000100200300400500000100000000000000000000000000100000000000100000100000000100200300000000100200000000000100200000100200300400000000000100000000000000000100000000000000000000000100000100200300400500600700800900a00b00c00d00e00f00000100000100000100000000000000100000000000100200000000100200300400500600700000000000000000100000100000000000000000000100000000100000000100000100000000100000000000000100200000000100200300000100000100000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e

theorem valid : Carrier.Law rule 248 schedule :=
  Lift.checked (k:=247) (rs:=[14, 30, 46, 62, 78, 94, 96, 98, 102, 103, 106, 107, 108, 109, 111, 112, 114, 116, 117, 119, 120, 122, 123, 124, 125, 126, 127, 129, 131, 132, 133, 134, 135, 143, 144, 147, 148, 149, 151, 152, 153, 154, 156, 158, 160, 176, 178, 179, 180, 181, 182, 183, 184, 186, 187, 188, 189, 190, 192, 193, 194, 199, 202, 203, 204, 207, 208, 212, 213, 215, 217, 218, 219, 221, 222, 223, 224, 225, 226, 227, 228, 230, 236, 238, 244, 245]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 14 rule :=
  Lift.compatible (k:=247) (rs:=[14, 30, 46, 62, 78, 94, 96, 98, 102, 103, 106, 107, 108, 109, 111, 112, 114, 116, 117, 119, 120, 122, 123, 124, 125, 126, 127, 129, 131, 132, 133, 134, 135, 143, 144, 147, 148, 149, 151, 152, 153, 154, 156, 158, 160, 176, 178, 179, 180, 181, 182, 183, 184, 186, 187, 188, 189, 190, 192, 193, 194, 199, 202, 203, 204, 207, 208, 212, 213, 215, 217, 218, 219, 221, 222, 223, 224, 225, 226, 227, 228, 230, 236, 238, 244, 245]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 248 schedule 10274 (start 20) gridRef16x688 := runRef16x688

theorem grid : Lift.gate 248 16 20 frame split 66174
    (Carrier.stop 248 schedule gridRef16x688) = true := by decide +kernel

theorem entered : Lift.Entry rule 66174 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-16,-17,33,40⟩ 247 20 66174
    (Carrier.stop 248 schedule gridRef16x688) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 66174 ≤ 247 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 66174 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 245 [14, 30, 46, 62, 78, 94, 96, 98, 102, 103, 106, 107, 108, 109, 111, 112, 114, 116, 117, 119, 120, 122, 123, 124, 125, 126, 127, 129, 131, 132, 133, 134, 135, 143, 144, 147, 148, 149, 151, 152, 153, 154, 156, 158, 160, 176, 178, 179, 180, 181, 182, 183, 184, 186, 187, 188, 189, 190, 192, 193, 194, 199, 202, 203, 204, 207, 208, 212, 213, 215, 217, 218, 219, 221, 222, 223, 224, 225, 226, 227, 228, 230, 236, 238, 244, 245]

theorem transferred : RawEntry witness split 66174 frame ∧ Lift.Compatible 14 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 66174 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 66174 (Lift.period 14) = turns split :=
  Lift.order (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=66174) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (66174+i)) 1212 (2,-2) :=
  Lift.carried (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=66174) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 247 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 66174 frame ∧
      Highway (fun i => orbit v (66174+i)) (Lift.period 14) (twice frame.unit) :=
  Completion.every (B:=247) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref16x688
