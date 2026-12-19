import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef16x840 230 0xf00000100200300400500000000100000000000100200000100000000100200300400000000100000100200300000000100200300000100200300400500600000000100200000100200000100000100000100000100000000100000100000100200000000000100000000100000000100000000100200300400000100000100000100000000100200000000100000000000000100200000000000000000100000100200300400500000000000000100200300000100000100000000100000000000100200300000000100000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e 25 "" 16384 9308
#last_grid gridRef16x840 runRef16x840

namespace Ref16x840
def rule := Lift.literal 229 [14, 30, 46, 62, 78, 93, 94, 96, 97, 101, 102, 103, 105, 106, 108, 110, 114, 115, 116, 117, 123, 125, 126, 127, 128, 129, 132, 133, 134, 135, 137, 138, 141, 142, 144, 146, 148, 153, 154, 156, 157, 159, 160, 162, 163, 164, 167, 169, 171, 172, 174, 176, 178, 180, 183, 186, 187, 194, 198, 199, 203, 205, 206, 211, 212, 214, 217, 218, 219, 221, 222, 228]
def split : Second.Split 14 := ⟨7,8,14,4,4,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-20,8),.west⟩
def schedule := 0xf00000100200300400500000000100000000000100200000100000000100200300400000000100000100200300000000100200300000100200300400500600000000100200000100200000100000100000100000100000000100000100000100200000000000100000000100000000100000000100200300400000100000100000100000000100200000000100000000000000100200000000000000000100000100200300400500000000000000100200300000100000100000000100000000000100200300000000100000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e

theorem valid : Carrier.Law rule 230 schedule :=
  Lift.checked (k:=229) (rs:=[14, 30, 46, 62, 78, 93, 94, 96, 97, 101, 102, 103, 105, 106, 108, 110, 114, 115, 116, 117, 123, 125, 126, 127, 128, 129, 132, 133, 134, 135, 137, 138, 141, 142, 144, 146, 148, 153, 154, 156, 157, 159, 160, 162, 163, 164, 167, 169, 171, 172, 174, 176, 178, 180, 183, 186, 187, 194, 198, 199, 203, 205, 206, 211, 212, 214, 217, 218, 219, 221, 222, 228]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 14 rule :=
  Lift.compatible (k:=229) (rs:=[14, 30, 46, 62, 78, 93, 94, 96, 97, 101, 102, 103, 105, 106, 108, 110, 114, 115, 116, 117, 123, 125, 126, 127, 128, 129, 132, 133, 134, 135, 137, 138, 141, 142, 144, 146, 148, 153, 154, 156, 157, 159, 160, 162, 163, 164, 167, 169, 171, 172, 174, 176, 178, 180, 183, 186, 187, 194, 198, 199, 203, 205, 206, 211, 212, 214, 217, 218, 219, 221, 222, 228]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 230 schedule 9308 (start 25) gridRef16x840 := runRef16x840

theorem grid : Lift.gate 230 24 25 frame split 74172
    (Carrier.stop 230 schedule gridRef16x840) = true := by decide +kernel

theorem entered : Lift.Entry rule 74172 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-21,-23,42,44⟩ 229 25 74172
    (Carrier.stop 230 schedule gridRef16x840) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 74172 ≤ 229 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 74172 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 228 [14, 30, 46, 62, 78, 93, 94, 96, 97, 101, 102, 103, 105, 106, 108, 110, 114, 115, 116, 117, 123, 125, 126, 127, 128, 129, 132, 133, 134, 135, 137, 138, 141, 142, 144, 146, 148, 153, 154, 156, 157, 159, 160, 162, 163, 164, 167, 169, 171, 172, 174, 176, 178, 180, 183, 186, 187, 194, 198, 199, 203, 205, 206, 211, 212, 214, 217, 218, 219, 221, 222, 228]

theorem transferred : RawEntry witness split 74172 frame ∧ Lift.Compatible 14 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 74172 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 74172 (Lift.period 14) = turns split :=
  Lift.order (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=74172) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (74172+i)) 1212 (-2,2) :=
  Lift.carried (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=74172) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 229 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 74172 frame ∧
      Highway (fun i => orbit v (74172+i)) (Lift.period 14) (twice frame.unit) :=
  Completion.every (B:=229) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref16x840
