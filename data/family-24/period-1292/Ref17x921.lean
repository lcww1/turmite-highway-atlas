import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef17x921 233 0x1000000000000000000100000100000100200000000000000100200300400500000000100000000100200300400500600000000100200300400000100000000000100200000100000000100000000000100000100200300000000100200000000000000100200000100000100000000100200300000000100200000100000000000000000100000000000100000100200000000100200300400000000100000100200000000100000000100200000100200300000000000100000000100000000100000000000000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f 19 "" 16384 12004
#last_grid gridRef17x921 runRef17x921

namespace Ref17x921
def rule := Lift.literal 232 [15, 32, 49, 66, 83, 99, 100, 101, 102, 103, 105, 106, 108, 109, 111, 112, 113, 117, 120, 121, 123, 124, 127, 129, 130, 135, 136, 139, 141, 142, 143, 145, 146, 147, 148, 149, 151, 154, 155, 159, 160, 162, 164, 167, 168, 169, 170, 173, 174, 178, 180, 181, 182, 184, 185, 187, 190, 191, 192, 194, 199, 200, 207, 208, 210, 211, 217, 218, 219, 220, 223, 225, 227, 228, 229, 230, 231]
def split : Second.Split 15 := ⟨4,1,9,8,12,6,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-3,-20),.south⟩
def schedule := 0x1000000000000000000100000100000100200000000000000100200300400500000000100000000100200300400500600000000100200300400000100000000000100200000100000000100000000000100000100200300000000100200000000000000100200000100000100000000100200300000000100200000100000000000000000100000000000100000100200000000100200300400000000100000100200000000100000000100200000100200300000000000100000000100000000100000000000000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f

theorem valid : Carrier.Law rule 233 schedule :=
  Lift.checked (k:=232) (rs:=[15, 32, 49, 66, 83, 99, 100, 101, 102, 103, 105, 106, 108, 109, 111, 112, 113, 117, 120, 121, 123, 124, 127, 129, 130, 135, 136, 139, 141, 142, 143, 145, 146, 147, 148, 149, 151, 154, 155, 159, 160, 162, 164, 167, 168, 169, 170, 173, 174, 178, 180, 181, 182, 184, 185, 187, 190, 191, 192, 194, 199, 200, 207, 208, 210, 211, 217, 218, 219, 220, 223, 225, 227, 228, 229, 230, 231]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 15 rule :=
  Lift.compatible (k:=232) (rs:=[15, 32, 49, 66, 83, 99, 100, 101, 102, 103, 105, 106, 108, 109, 111, 112, 113, 117, 120, 121, 123, 124, 127, 129, 130, 135, 136, 139, 141, 142, 143, 145, 146, 147, 148, 149, 151, 154, 155, 159, 160, 162, 164, 167, 168, 169, 170, 173, 174, 178, 180, 181, 182, 184, 185, 187, 190, 191, 192, 194, 199, 200, 207, 208, 210, 211, 217, 218, 219, 220, 223, 225, 227, 228, 229, 230, 231]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 233 schedule 12004 (start 19) gridRef17x921 := runRef17x921

theorem grid : Lift.gate 233 13 19 frame split 91637
    (Carrier.stop 233 schedule gridRef17x921) = true := by decide +kernel

theorem entered : Lift.Entry rule 91637 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-15,-21,35,47⟩ 232 19 91637
    (Carrier.stop 233 schedule gridRef17x921) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 91637 ≤ 232 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 91637 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 231 [15, 32, 49, 66, 83, 99, 100, 101, 102, 103, 105, 106, 108, 109, 111, 112, 113, 117, 120, 121, 123, 124, 127, 129, 130, 135, 136, 139, 141, 142, 143, 145, 146, 147, 148, 149, 151, 154, 155, 159, 160, 162, 164, 167, 168, 169, 170, 173, 174, 178, 180, 181, 182, 184, 185, 187, 190, 191, 192, 194, 199, 200, 207, 208, 210, 211, 217, 218, 219, 220, 223, 225, 227, 228, 229, 230, 231]

theorem transferred : RawEntry witness split 91637 frame ∧ Lift.Compatible 15 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 91637 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 91637 (Lift.period 15) = turns split :=
  Lift.order (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=91637) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (91637+i)) 1292 (-2,-2) :=
  Lift.carried (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=91637) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 232 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 91637 frame ∧
      Highway (fun i => orbit v (91637+i)) (Lift.period 15) (twice frame.unit) :=
  Completion.every (B:=232) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref17x921
