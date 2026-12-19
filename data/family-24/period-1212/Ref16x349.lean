import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef16x349 248 0xf00000100000000100200000000000100200000000000000000000100200000100000100200000100000100000100200000000000100000100000100200300000000000000100200000100000000100000000000000000000100200000000000000100000100200000100000100000000000100200300000100000000000100200300400500000000000100200300400500600700800000100000100200300000100200300000100200300400000000100200000000100200300400500600000000000100000000000100200300400000000100000000000100200300400000000100000100200300400500600700800900a00b00c00d00e00f01001100000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e 30 "" 16384 15125
#last_grid gridRef16x349 runRef16x349

namespace Ref16x349
def rule := Lift.literal 247 [14, 30, 46, 62, 78, 96, 98, 99, 104, 105, 106, 108, 109, 114, 115, 116, 118, 119, 120, 127, 128, 131, 132, 137, 141, 145, 147, 156, 157, 158, 164, 165, 166, 168, 172, 173, 174, 176, 178, 181, 183, 184, 185, 186, 189, 190, 191, 192, 193, 194, 196, 197, 199, 202, 203, 204, 205, 209, 211, 213, 214, 215, 218, 220, 222, 225, 227, 230, 231, 232, 233, 234, 235, 238, 239, 240, 243, 244, 246]
def split : Second.Split 14 := ⟨1,10,4,10,2,10,rfl,rfl,rfl⟩
def frame : Frame := ⟨(8,-20),.east⟩
def schedule := 0xf00000100000000100200000000000100200000000000000000000100200000100000100200000100000100000100200000000000100000100000100200300000000000000100200000100000000100000000000000000000100200000000000000100000100200000100000100000000000100200300000100000000000100200300400500000000000100200300400500600700800000100000100200300000100200300000100200300400000000100200000000100200300400500600000000000100000000000100200300400000000100000000000100200300400000000100000100200300400500600700800900a00b00c00d00e00f01001100000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e

theorem valid : Carrier.Law rule 248 schedule :=
  Lift.checked (k:=247) (rs:=[14, 30, 46, 62, 78, 96, 98, 99, 104, 105, 106, 108, 109, 114, 115, 116, 118, 119, 120, 127, 128, 131, 132, 137, 141, 145, 147, 156, 157, 158, 164, 165, 166, 168, 172, 173, 174, 176, 178, 181, 183, 184, 185, 186, 189, 190, 191, 192, 193, 194, 196, 197, 199, 202, 203, 204, 205, 209, 211, 213, 214, 215, 218, 220, 222, 225, 227, 230, 231, 232, 233, 234, 235, 238, 239, 240, 243, 244, 246]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 14 rule :=
  Lift.compatible (k:=247) (rs:=[14, 30, 46, 62, 78, 96, 98, 99, 104, 105, 106, 108, 109, 114, 115, 116, 118, 119, 120, 127, 128, 131, 132, 137, 141, 145, 147, 156, 157, 158, 164, 165, 166, 168, 172, 173, 174, 176, 178, 181, 183, 184, 185, 186, 189, 190, 191, 192, 193, 194, 196, 197, 199, 202, 203, 204, 205, 209, 211, 213, 214, 215, 218, 220, 222, 225, 227, 230, 231, 232, 233, 234, 235, 238, 239, 240, 243, 244, 246]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 248 schedule 15125 (start 30) gridRef16x349 := runRef16x349

theorem grid : Lift.gate 248 15 30 frame split 131456
    (Carrier.stop 248 schedule gridRef16x349) = true := by decide +kernel

theorem entered : Lift.Entry rule 131456 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-26,-23,48,52⟩ 247 30 131456
    (Carrier.stop 248 schedule gridRef16x349) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 131456 ≤ 247 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 131456 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 246 [14, 30, 46, 62, 78, 96, 98, 99, 104, 105, 106, 108, 109, 114, 115, 116, 118, 119, 120, 127, 128, 131, 132, 137, 141, 145, 147, 156, 157, 158, 164, 165, 166, 168, 172, 173, 174, 176, 178, 181, 183, 184, 185, 186, 189, 190, 191, 192, 193, 194, 196, 197, 199, 202, 203, 204, 205, 209, 211, 213, 214, 215, 218, 220, 222, 225, 227, 230, 231, 232, 233, 234, 235, 238, 239, 240, 243, 244, 246]

theorem transferred : RawEntry witness split 131456 frame ∧ Lift.Compatible 14 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 131456 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 131456 (Lift.period 14) = turns split :=
  Lift.order (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=131456) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (131456+i)) 1212 (2,-2) :=
  Lift.carried (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=131456) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 247 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 131456 frame ∧
      Highway (fun i => orbit v (131456+i)) (Lift.period 14) (twice frame.unit) :=
  Completion.every (B:=247) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref16x349
