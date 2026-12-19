import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef16x257 238 0xf00000100000000100000000000000000000000000100000100200000100000000100200000100000100000100200300000100000000000100000000100000100200000100000000000100000100000100200300000000000100200300400000000000000000000000100000100200000100000100200300400500000000100000100200000000100000000000100200000000000100200300400500600000100200000100200300000000000000100000100000000100000100200000000100000100200000100000000100200300400000100200300000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e 31 "" 16384 20595
#last_grid gridRef16x257 runRef16x257

namespace Ref16x257
def rule := Lift.literal 237 [14, 30, 46, 62, 78, 93, 94, 98, 103, 104, 106, 109, 111, 112, 115, 117, 118, 120, 122, 123, 124, 125, 129, 132, 139, 140, 141, 144, 145, 146, 148, 149, 152, 154, 155, 161, 163, 166, 168, 169, 170, 171, 172, 173, 174, 179, 180, 181, 185, 187, 189, 190, 191, 193, 196, 198, 199, 201, 202, 203, 205, 209, 211, 213, 216, 217, 219, 222, 224, 225, 226, 227, 228, 229, 230, 231, 233, 234, 236]
def split : Second.Split 14 := ⟨1,4,2,10,8,12,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-21,21),.west⟩
def schedule := 0xf00000100000000100000000000000000000000000100000100200000100000000100200000100000100000100200300000100000000000100000000100000100200000100000000000100000100000100200300000000000100200300400000000000000000000000100000100200000100000100200300400500000000100000100200000000100000000000100200000000000100200300400500600000100200000100200300000000000000100000100000000100000100200000000100000100200000100000000100200300400000100200300000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e

theorem valid : Carrier.Law rule 238 schedule :=
  Lift.checked (k:=237) (rs:=[14, 30, 46, 62, 78, 93, 94, 98, 103, 104, 106, 109, 111, 112, 115, 117, 118, 120, 122, 123, 124, 125, 129, 132, 139, 140, 141, 144, 145, 146, 148, 149, 152, 154, 155, 161, 163, 166, 168, 169, 170, 171, 172, 173, 174, 179, 180, 181, 185, 187, 189, 190, 191, 193, 196, 198, 199, 201, 202, 203, 205, 209, 211, 213, 216, 217, 219, 222, 224, 225, 226, 227, 228, 229, 230, 231, 233, 234, 236]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 14 rule :=
  Lift.compatible (k:=237) (rs:=[14, 30, 46, 62, 78, 93, 94, 98, 103, 104, 106, 109, 111, 112, 115, 117, 118, 120, 122, 123, 124, 125, 129, 132, 139, 140, 141, 144, 145, 146, 148, 149, 152, 154, 155, 161, 163, 166, 168, 169, 170, 171, 172, 173, 174, 179, 180, 181, 185, 187, 189, 190, 191, 193, 196, 198, 199, 201, 202, 203, 205, 209, 211, 213, 216, 217, 219, 222, 224, 225, 226, 227, 228, 229, 230, 231, 233, 234, 236]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 238 schedule 20595 (start 31) gridRef16x257 := runRef16x257

theorem grid : Lift.gate 238 15 31 frame split 136722
    (Carrier.stop 238 schedule gridRef16x257) = true := by decide +kernel

theorem entered : Lift.Entry rule 136722 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-27,-15,51,40⟩ 237 31 136722
    (Carrier.stop 238 schedule gridRef16x257) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 136722 ≤ 237 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 136722 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 236 [14, 30, 46, 62, 78, 93, 94, 98, 103, 104, 106, 109, 111, 112, 115, 117, 118, 120, 122, 123, 124, 125, 129, 132, 139, 140, 141, 144, 145, 146, 148, 149, 152, 154, 155, 161, 163, 166, 168, 169, 170, 171, 172, 173, 174, 179, 180, 181, 185, 187, 189, 190, 191, 193, 196, 198, 199, 201, 202, 203, 205, 209, 211, 213, 216, 217, 219, 222, 224, 225, 226, 227, 228, 229, 230, 231, 233, 234, 236]

theorem transferred : RawEntry witness split 136722 frame ∧ Lift.Compatible 14 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 136722 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 136722 (Lift.period 14) = turns split :=
  Lift.order (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=136722) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (136722+i)) 1212 (-2,2) :=
  Lift.carried (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=136722) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 237 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 136722 frame ∧
      Highway (fun i => orbit v (136722+i)) (Lift.period 14) (twice frame.unit) :=
  Completion.every (B:=237) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref16x257
