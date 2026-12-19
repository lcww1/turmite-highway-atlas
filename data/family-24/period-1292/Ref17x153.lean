import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef17x153 235 0x1000000100000100000000100000000000100200300400500600000000000000000000000100000100000100000000100200000100000100200000100000000100000000000000000100200000100200300400000000000000000100200300000000100200000000100000000100000100200300400500000000100200000100000000000000000100000000000100000100200000000100200300400000000100000100200000000100000000100200000100200300000000000100000000100000000100000000000000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f 22 "" 16384 16802
#last_grid gridRef17x153 runRef17x153

namespace Ref17x153
def rule := Lift.literal 234 [15, 32, 49, 66, 83, 99, 100, 101, 102, 103, 105, 106, 108, 109, 111, 112, 113, 117, 120, 121, 123, 124, 127, 129, 130, 135, 136, 139, 141, 142, 143, 145, 146, 147, 148, 149, 151, 154, 155, 161, 163, 164, 166, 167, 170, 171, 175, 176, 177, 178, 179, 184, 187, 188, 189, 190, 191, 193, 194, 196, 199, 201, 204, 205, 207, 209, 211, 212, 213, 214, 215, 216, 217, 224, 225, 226, 228, 229, 231, 233]
def split : Second.Split 15 := ⟨0,9,9,12,4,6,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-1,-18),.south⟩
def schedule := 0x1000000100000100000000100000000000100200300400500600000000000000000000000100000100000100000000100200000100000100200000100000000100000000000000000100200000100200300400000000000000000100200300000000100200000000100000000100000100200300400500000000100200000100000000000000000100000000000100000100200000000100200300400000000100000100200000000100000000100200000100200300000000000100000000100000000100000000000000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f

theorem valid : Carrier.Law rule 235 schedule :=
  Lift.checked (k:=234) (rs:=[15, 32, 49, 66, 83, 99, 100, 101, 102, 103, 105, 106, 108, 109, 111, 112, 113, 117, 120, 121, 123, 124, 127, 129, 130, 135, 136, 139, 141, 142, 143, 145, 146, 147, 148, 149, 151, 154, 155, 161, 163, 164, 166, 167, 170, 171, 175, 176, 177, 178, 179, 184, 187, 188, 189, 190, 191, 193, 194, 196, 199, 201, 204, 205, 207, 209, 211, 212, 213, 214, 215, 216, 217, 224, 225, 226, 228, 229, 231, 233]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 15 rule :=
  Lift.compatible (k:=234) (rs:=[15, 32, 49, 66, 83, 99, 100, 101, 102, 103, 105, 106, 108, 109, 111, 112, 113, 117, 120, 121, 123, 124, 127, 129, 130, 135, 136, 139, 141, 142, 143, 145, 146, 147, 148, 149, 151, 154, 155, 161, 163, 164, 166, 167, 170, 171, 175, 176, 177, 178, 179, 184, 187, 188, 189, 190, 191, 193, 194, 196, 199, 201, 204, 205, 207, 209, 211, 212, 213, 214, 215, 216, 217, 224, 225, 226, 228, 229, 231, 233]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 235 schedule 16802 (start 22) gridRef17x153 := runRef17x153

theorem grid : Lift.gate 235 13 22 frame split 114121
    (Carrier.stop 235 schedule gridRef17x153) = true := by decide +kernel

theorem entered : Lift.Entry rule 114121 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-18,-19,42,47⟩ 234 22 114121
    (Carrier.stop 235 schedule gridRef17x153) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 114121 ≤ 234 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 114121 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 233 [15, 32, 49, 66, 83, 99, 100, 101, 102, 103, 105, 106, 108, 109, 111, 112, 113, 117, 120, 121, 123, 124, 127, 129, 130, 135, 136, 139, 141, 142, 143, 145, 146, 147, 148, 149, 151, 154, 155, 161, 163, 164, 166, 167, 170, 171, 175, 176, 177, 178, 179, 184, 187, 188, 189, 190, 191, 193, 194, 196, 199, 201, 204, 205, 207, 209, 211, 212, 213, 214, 215, 216, 217, 224, 225, 226, 228, 229, 231, 233]

theorem transferred : RawEntry witness split 114121 frame ∧ Lift.Compatible 15 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 114121 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 114121 (Lift.period 15) = turns split :=
  Lift.order (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=114121) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (114121+i)) 1292 (-2,-2) :=
  Lift.carried (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=114121) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 234 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 114121 frame ∧
      Highway (fun i => orbit v (114121+i)) (Lift.period 15) (twice frame.unit) :=
  Completion.every (B:=234) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref17x153
