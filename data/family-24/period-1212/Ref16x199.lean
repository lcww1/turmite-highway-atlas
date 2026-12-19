import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef16x199 241 0xf00000100000000000100000000000100200000100000000000100000100000000000000000000000000100000100000100200300000000000000100200000100000000100000000000000000000100200000000000000100000100200000100000100000000000100200300000100000000000100200300400500000000000100200300400500600700800000100000100200300000100200300000100200300400000000100200000000100200300400500600000000000100000000000100200300400000000100000000000100200300400000000100000100200300400500600700800900a00b00c00d00e00f01001100000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e 29 "" 16384 12432
#last_grid gridRef16x199 runRef16x199

namespace Ref16x199
def rule := Lift.literal 240 [14, 30, 46, 62, 78, 96, 98, 99, 104, 105, 106, 108, 109, 114, 115, 116, 118, 119, 120, 127, 128, 131, 132, 137, 141, 145, 147, 156, 157, 158, 164, 165, 166, 168, 172, 173, 174, 176, 178, 181, 183, 184, 185, 186, 189, 190, 191, 192, 193, 194, 196, 197, 199, 202, 203, 204, 205, 209, 211, 213, 214, 215, 216, 217, 218, 219, 220, 222, 224, 225, 226, 228, 231, 232, 233, 235, 236, 237, 239]
def split : Second.Split 14 := ⟨10,12,10,1,0,4,rfl,rfl,rfl⟩
def frame : Frame := ⟨(7,-19),.east⟩
def schedule := 0xf00000100000000000100000000000100200000100000000000100000100000000000000000000000000100000100000100200300000000000000100200000100000000100000000000000000000100200000000000000100000100200000100000100000000000100200300000100000000000100200300400500000000000100200300400500600700800000100000100200300000100200300000100200300400000000100200000000100200300400500600000000000100000000000100200300400000000100000000000100200300400000000100000100200300400500600700800900a00b00c00d00e00f01001100000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e

theorem valid : Carrier.Law rule 241 schedule :=
  Lift.checked (k:=240) (rs:=[14, 30, 46, 62, 78, 96, 98, 99, 104, 105, 106, 108, 109, 114, 115, 116, 118, 119, 120, 127, 128, 131, 132, 137, 141, 145, 147, 156, 157, 158, 164, 165, 166, 168, 172, 173, 174, 176, 178, 181, 183, 184, 185, 186, 189, 190, 191, 192, 193, 194, 196, 197, 199, 202, 203, 204, 205, 209, 211, 213, 214, 215, 216, 217, 218, 219, 220, 222, 224, 225, 226, 228, 231, 232, 233, 235, 236, 237, 239]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 14 rule :=
  Lift.compatible (k:=240) (rs:=[14, 30, 46, 62, 78, 96, 98, 99, 104, 105, 106, 108, 109, 114, 115, 116, 118, 119, 120, 127, 128, 131, 132, 137, 141, 145, 147, 156, 157, 158, 164, 165, 166, 168, 172, 173, 174, 176, 178, 181, 183, 184, 185, 186, 189, 190, 191, 192, 193, 194, 196, 197, 199, 202, 203, 204, 205, 209, 211, 213, 214, 215, 216, 217, 218, 219, 220, 222, 224, 225, 226, 228, 231, 232, 233, 235, 236, 237, 239]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 241 schedule 12432 (start 29) gridRef16x199 := runRef16x199

theorem grid : Lift.gate 241 15 29 frame split 110318
    (Carrier.stop 241 schedule gridRef16x199) = true := by decide +kernel

theorem entered : Lift.Entry rule 110318 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-25,-22,46,50⟩ 240 29 110318
    (Carrier.stop 241 schedule gridRef16x199) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 110318 ≤ 240 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 110318 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 239 [14, 30, 46, 62, 78, 96, 98, 99, 104, 105, 106, 108, 109, 114, 115, 116, 118, 119, 120, 127, 128, 131, 132, 137, 141, 145, 147, 156, 157, 158, 164, 165, 166, 168, 172, 173, 174, 176, 178, 181, 183, 184, 185, 186, 189, 190, 191, 192, 193, 194, 196, 197, 199, 202, 203, 204, 205, 209, 211, 213, 214, 215, 216, 217, 218, 219, 220, 222, 224, 225, 226, 228, 231, 232, 233, 235, 236, 237, 239]

theorem transferred : RawEntry witness split 110318 frame ∧ Lift.Compatible 14 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 110318 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 110318 (Lift.period 14) = turns split :=
  Lift.order (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=110318) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (110318+i)) 1212 (2,-2) :=
  Lift.carried (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=110318) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 240 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 110318 frame ∧
      Highway (fun i => orbit v (110318+i)) (Lift.period 14) (twice frame.unit) :=
  Completion.every (B:=240) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref16x199
