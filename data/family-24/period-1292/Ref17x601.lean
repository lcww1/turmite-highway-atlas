import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef17x601 240 0x1000000100200000100000100200300400000100200300000100200300000100000000100200000100000000000000000100200000000100000100200300000100200000000000000000000000100200300400000000000100000000100000000000000100000100200300400500600700000100000100000000100200300000000100200000100000000000000000100000000000100000100200000000100200300400000000100000100200000000100000000100200000100200300000000000100000000100000000100000000000000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f 19 "" 16384 16265
#last_grid gridRef17x601 runRef17x601

namespace Ref17x601
def rule := Lift.literal 239 [15, 32, 49, 66, 83, 99, 100, 101, 102, 103, 105, 106, 108, 109, 111, 112, 113, 117, 120, 121, 123, 124, 127, 129, 130, 135, 136, 139, 141, 142, 143, 145, 146, 147, 148, 149, 151, 154, 155, 159, 160, 162, 164, 172, 174, 175, 176, 177, 179, 180, 182, 183, 184, 189, 190, 191, 192, 193, 194, 195, 198, 202, 204, 205, 208, 209, 210, 211, 212, 214, 217, 218, 220, 224, 228, 233, 235, 238]
def split : Second.Split 15 := ⟨10,4,6,2,9,9,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-2,-19),.south⟩
def schedule := 0x1000000100200000100000100200300400000100200300000100200300000100000000100200000100000000000000000100200000000100000100200300000100200000000000000000000000100200300400000000000100000000100000000000000100000100200300400500600700000100000100000000100200300000000100200000100000000000000000100000000000100000100200000000100200300400000000100000100200000000100000000100200000100200300000000000100000000100000000100000000000000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f

theorem valid : Carrier.Law rule 240 schedule :=
  Lift.checked (k:=239) (rs:=[15, 32, 49, 66, 83, 99, 100, 101, 102, 103, 105, 106, 108, 109, 111, 112, 113, 117, 120, 121, 123, 124, 127, 129, 130, 135, 136, 139, 141, 142, 143, 145, 146, 147, 148, 149, 151, 154, 155, 159, 160, 162, 164, 172, 174, 175, 176, 177, 179, 180, 182, 183, 184, 189, 190, 191, 192, 193, 194, 195, 198, 202, 204, 205, 208, 209, 210, 211, 212, 214, 217, 218, 220, 224, 228, 233, 235, 238]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 15 rule :=
  Lift.compatible (k:=239) (rs:=[15, 32, 49, 66, 83, 99, 100, 101, 102, 103, 105, 106, 108, 109, 111, 112, 113, 117, 120, 121, 123, 124, 127, 129, 130, 135, 136, 139, 141, 142, 143, 145, 146, 147, 148, 149, 151, 154, 155, 159, 160, 162, 164, 172, 174, 175, 176, 177, 179, 180, 182, 183, 184, 189, 190, 191, 192, 193, 194, 195, 198, 202, 204, 205, 208, 209, 210, 211, 212, 214, 217, 218, 220, 224, 228, 233, 235, 238]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 240 schedule 16265 (start 19) gridRef17x601 := runRef17x601

theorem grid : Lift.gate 240 13 19 frame split 111651
    (Carrier.stop 240 schedule gridRef17x601) = true := by decide +kernel

theorem entered : Lift.Entry rule 111651 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-15,-20,42,50⟩ 239 19 111651
    (Carrier.stop 240 schedule gridRef17x601) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 111651 ≤ 239 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 111651 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 238 [15, 32, 49, 66, 83, 99, 100, 101, 102, 103, 105, 106, 108, 109, 111, 112, 113, 117, 120, 121, 123, 124, 127, 129, 130, 135, 136, 139, 141, 142, 143, 145, 146, 147, 148, 149, 151, 154, 155, 159, 160, 162, 164, 172, 174, 175, 176, 177, 179, 180, 182, 183, 184, 189, 190, 191, 192, 193, 194, 195, 198, 202, 204, 205, 208, 209, 210, 211, 212, 214, 217, 218, 220, 224, 228, 233, 235, 238]

theorem transferred : RawEntry witness split 111651 frame ∧ Lift.Compatible 15 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 111651 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 111651 (Lift.period 15) = turns split :=
  Lift.order (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=111651) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (111651+i)) 1292 (-2,-2) :=
  Lift.carried (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=111651) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 239 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 111651 frame ∧
      Highway (fun i => orbit v (111651+i)) (Lift.period 15) (twice frame.unit) :=
  Completion.every (B:=239) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref17x601
