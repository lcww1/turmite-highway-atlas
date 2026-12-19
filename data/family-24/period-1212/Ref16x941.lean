import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef16x941 240 0xf01001101201300000100200300000000000000000100200000100000100000100000100000000000100000000100200000000100200300000000000100200300400000100200300400000100000100000100000000000100200000100000100000000100200300400500600000100000000100000100000100200300400500600700800900000100200300000100000100000000000100000000000000000100000000100200300400500600000100200300000000000100200300000100200000100200300400500000000100200300400500600000000000000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e 21 "" 16384 7032
#last_grid gridRef16x941 runRef16x941

namespace Ref16x941
def rule := Lift.literal 239 [14, 30, 46, 62, 78, 93, 94, 95, 96, 97, 104, 105, 111, 114, 118, 119, 120, 124, 131, 132, 134, 135, 136, 137, 138, 140, 141, 142, 144, 146, 150, 160, 162, 164, 165, 167, 174, 175, 177, 179, 182, 183, 184, 186, 188, 190, 195, 200, 201, 202, 206, 207, 210, 211, 213, 214, 215, 217, 219, 221, 223, 226, 227, 228, 229, 230, 234]
def split : Second.Split 14 := ⟨4,10,11,7,2,3,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-5,-22),.south⟩
def schedule := 0xf01001101201300000100200300000000000000000100200000100000100000100000100000000000100000000100200000000100200300000000000100200300400000100200300400000100000100000100000000000100200000100000100000000100200300400500600000100000000100000100000100200300400500600700800900000100200300000100000100000000000100000000000000000100000000100200300400500600000100200300000000000100200300000100200000100200300400500000000100200300400500600000000000000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e

theorem valid : Carrier.Law rule 240 schedule :=
  Lift.checked (k:=239) (rs:=[14, 30, 46, 62, 78, 93, 94, 95, 96, 97, 104, 105, 111, 114, 118, 119, 120, 124, 131, 132, 134, 135, 136, 137, 138, 140, 141, 142, 144, 146, 150, 160, 162, 164, 165, 167, 174, 175, 177, 179, 182, 183, 184, 186, 188, 190, 195, 200, 201, 202, 206, 207, 210, 211, 213, 214, 215, 217, 219, 221, 223, 226, 227, 228, 229, 230, 234]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 14 rule :=
  Lift.compatible (k:=239) (rs:=[14, 30, 46, 62, 78, 93, 94, 95, 96, 97, 104, 105, 111, 114, 118, 119, 120, 124, 131, 132, 134, 135, 136, 137, 138, 140, 141, 142, 144, 146, 150, 160, 162, 164, 165, 167, 174, 175, 177, 179, 182, 183, 184, 186, 188, 190, 195, 200, 201, 202, 206, 207, 210, 211, 213, 214, 215, 217, 219, 221, 223, 226, 227, 228, 229, 230, 234]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 240 schedule 7032 (start 21) gridRef16x941 := runRef16x941

theorem grid : Lift.gate 240 13 21 frame split 62237
    (Carrier.stop 240 schedule gridRef16x941) = true := by decide +kernel

theorem entered : Lift.Entry rule 62237 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-17,-23,45,35⟩ 239 21 62237
    (Carrier.stop 240 schedule gridRef16x941) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 62237 ≤ 239 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 62237 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 234 [14, 30, 46, 62, 78, 93, 94, 95, 96, 97, 104, 105, 111, 114, 118, 119, 120, 124, 131, 132, 134, 135, 136, 137, 138, 140, 141, 142, 144, 146, 150, 160, 162, 164, 165, 167, 174, 175, 177, 179, 182, 183, 184, 186, 188, 190, 195, 200, 201, 202, 206, 207, 210, 211, 213, 214, 215, 217, 219, 221, 223, 226, 227, 228, 229, 230, 234]

theorem transferred : RawEntry witness split 62237 frame ∧ Lift.Compatible 14 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 62237 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 62237 (Lift.period 14) = turns split :=
  Lift.order (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=62237) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (62237+i)) 1212 (-2,-2) :=
  Lift.carried (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=62237) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 239 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 62237 frame ∧
      Highway (fun i => orbit v (62237+i)) (Lift.period 14) (twice frame.unit) :=
  Completion.every (B:=239) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref16x941
