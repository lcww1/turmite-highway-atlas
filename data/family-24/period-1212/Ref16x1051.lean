import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef16x1051 240 0xf01001101201301401500000000100000100200000000100000000100000000000100200300000000100000000000000100200000000000000000000000000000100000000000100000000000000100000100000000000100200300400000100000000000100200300000100200000100000100000000100200000000000000100000000000100000000100000000100000000100200000100000000000100200300400500000100000100200000000000000000100200300000000000000000000000000000100200300000100200000100200300000000000000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e 30 "" 16384 8410
#last_grid gridRef16x1051 runRef16x1051

namespace Ref16x1051
def rule := Lift.literal 239 [14, 30, 46, 62, 78, 93, 94, 95, 96, 97, 101, 104, 108, 109, 110, 111, 112, 113, 114, 115, 116, 120, 121, 122, 123, 124, 127, 129, 135, 136, 137, 139, 142, 143, 145, 146, 148, 149, 151, 152, 153, 155, 156, 157, 158, 161, 162, 164, 166, 169, 173, 174, 175, 177, 182, 183, 184, 186, 188, 189, 190, 191, 193, 194, 195, 197, 198, 199, 200, 201, 202, 203, 204, 205, 208, 209, 210, 211, 213, 214, 218, 219, 220, 222, 223, 225, 226, 229, 231, 232]
def split : Second.Split 14 := ⟨5,5,1,6,7,13,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-5,-22),.south⟩
def schedule := 0xf01001101201301401500000000100000100200000000100000000100000000000100200300000000100000000000000100200000000000000000000000000000100000000000100000000000000100000100000000000100200300400000100000000000100200300000100200000100000100000000100200000000000000100000000000100000000100000000100000000100200000100000000000100200300400500000100000100200000000000000000100200300000000000000000000000000000100200300000100200000100200300000000000000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e

theorem valid : Carrier.Law rule 240 schedule :=
  Lift.checked (k:=239) (rs:=[14, 30, 46, 62, 78, 93, 94, 95, 96, 97, 101, 104, 108, 109, 110, 111, 112, 113, 114, 115, 116, 120, 121, 122, 123, 124, 127, 129, 135, 136, 137, 139, 142, 143, 145, 146, 148, 149, 151, 152, 153, 155, 156, 157, 158, 161, 162, 164, 166, 169, 173, 174, 175, 177, 182, 183, 184, 186, 188, 189, 190, 191, 193, 194, 195, 197, 198, 199, 200, 201, 202, 203, 204, 205, 208, 209, 210, 211, 213, 214, 218, 219, 220, 222, 223, 225, 226, 229, 231, 232]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 14 rule :=
  Lift.compatible (k:=239) (rs:=[14, 30, 46, 62, 78, 93, 94, 95, 96, 97, 101, 104, 108, 109, 110, 111, 112, 113, 114, 115, 116, 120, 121, 122, 123, 124, 127, 129, 135, 136, 137, 139, 142, 143, 145, 146, 148, 149, 151, 152, 153, 155, 156, 157, 158, 161, 162, 164, 166, 169, 173, 174, 175, 177, 182, 183, 184, 186, 188, 189, 190, 191, 193, 194, 195, 197, 198, 199, 200, 201, 202, 203, 204, 205, 208, 209, 210, 211, 213, 214, 218, 219, 220, 222, 223, 225, 226, 229, 231, 232]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 240 schedule 8410 (start 30) gridRef16x1051 := runRef16x1051

theorem grid : Lift.gate 240 13 30 frame split 73273
    (Carrier.stop 240 schedule gridRef16x1051) = true := by decide +kernel

theorem entered : Lift.Entry rule 73273 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-26,-23,50,37⟩ 239 30 73273
    (Carrier.stop 240 schedule gridRef16x1051) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 73273 ≤ 239 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 73273 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 232 [14, 30, 46, 62, 78, 93, 94, 95, 96, 97, 101, 104, 108, 109, 110, 111, 112, 113, 114, 115, 116, 120, 121, 122, 123, 124, 127, 129, 135, 136, 137, 139, 142, 143, 145, 146, 148, 149, 151, 152, 153, 155, 156, 157, 158, 161, 162, 164, 166, 169, 173, 174, 175, 177, 182, 183, 184, 186, 188, 189, 190, 191, 193, 194, 195, 197, 198, 199, 200, 201, 202, 203, 204, 205, 208, 209, 210, 211, 213, 214, 218, 219, 220, 222, 223, 225, 226, 229, 231, 232]

theorem transferred : RawEntry witness split 73273 frame ∧ Lift.Compatible 14 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 73273 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 73273 (Lift.period 14) = turns split :=
  Lift.order (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=73273) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (73273+i)) 1212 (-2,-2) :=
  Lift.carried (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=73273) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 239 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 73273 frame ∧
      Highway (fun i => orbit v (73273+i)) (Lift.period 14) (twice frame.unit) :=
  Completion.every (B:=239) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref16x1051
