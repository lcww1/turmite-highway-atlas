import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef17x761 228 0x1000000000000000100000100200000000000100200000000100000100200300000000000000100000100200300400500600000100200300400000000100200300400000000100200000100200000000100200300000000000100000100200000000100200000100000100200000000100200000100000000000000000100000000000100000100200000000100200300400000000100000100200000000100000000100200000100200300000000000100000000100000000100000000000000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f 21 "" 16384 12550
#last_grid gridRef17x761 runRef17x761

namespace Ref17x761
def rule := Lift.literal 227 [15, 32, 49, 66, 83, 99, 100, 101, 102, 103, 105, 106, 108, 109, 111, 112, 113, 117, 120, 121, 123, 124, 127, 129, 130, 135, 136, 139, 141, 142, 143, 145, 146, 147, 148, 149, 151, 154, 155, 158, 160, 163, 164, 167, 169, 170, 171, 175, 176, 179, 182, 183, 188, 189, 194, 201, 203, 204, 205, 206, 210, 212, 213, 216, 217, 218, 221, 223, 224, 225, 226]
def split : Second.Split 15 := ⟨3,5,9,9,8,6,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-3,-20),.south⟩
def schedule := 0x1000000000000000100000100200000000000100200000000100000100200300000000000000100000100200300400500600000100200300400000000100200300400000000100200000100200000000100200300000000000100000100200000000100200000100000100200000000100200000100000000000000000100000000000100000100200000000100200300400000000100000100200000000100000000100200000100200300000000000100000000100000000100000000000000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f

theorem valid : Carrier.Law rule 228 schedule :=
  Lift.checked (k:=227) (rs:=[15, 32, 49, 66, 83, 99, 100, 101, 102, 103, 105, 106, 108, 109, 111, 112, 113, 117, 120, 121, 123, 124, 127, 129, 130, 135, 136, 139, 141, 142, 143, 145, 146, 147, 148, 149, 151, 154, 155, 158, 160, 163, 164, 167, 169, 170, 171, 175, 176, 179, 182, 183, 188, 189, 194, 201, 203, 204, 205, 206, 210, 212, 213, 216, 217, 218, 221, 223, 224, 225, 226]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 15 rule :=
  Lift.compatible (k:=227) (rs:=[15, 32, 49, 66, 83, 99, 100, 101, 102, 103, 105, 106, 108, 109, 111, 112, 113, 117, 120, 121, 123, 124, 127, 129, 130, 135, 136, 139, 141, 142, 143, 145, 146, 147, 148, 149, 151, 154, 155, 158, 160, 163, 164, 167, 169, 170, 171, 175, 176, 179, 182, 183, 188, 189, 194, 201, 203, 204, 205, 206, 210, 212, 213, 216, 217, 218, 221, 223, 224, 225, 226]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 228 schedule 12550 (start 21) gridRef17x761 := runRef17x761

theorem grid : Lift.gate 228 13 21 frame split 114245
    (Carrier.stop 228 schedule gridRef17x761) = true := by decide +kernel

theorem entered : Lift.Entry rule 114245 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-17,-21,45,55⟩ 227 21 114245
    (Carrier.stop 228 schedule gridRef17x761) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 114245 ≤ 227 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 114245 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 226 [15, 32, 49, 66, 83, 99, 100, 101, 102, 103, 105, 106, 108, 109, 111, 112, 113, 117, 120, 121, 123, 124, 127, 129, 130, 135, 136, 139, 141, 142, 143, 145, 146, 147, 148, 149, 151, 154, 155, 158, 160, 163, 164, 167, 169, 170, 171, 175, 176, 179, 182, 183, 188, 189, 194, 201, 203, 204, 205, 206, 210, 212, 213, 216, 217, 218, 221, 223, 224, 225, 226]

theorem transferred : RawEntry witness split 114245 frame ∧ Lift.Compatible 15 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 114245 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 114245 (Lift.period 15) = turns split :=
  Lift.order (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=114245) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (114245+i)) 1292 (-2,-2) :=
  Lift.carried (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=114245) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 227 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 114245 frame ∧
      Highway (fun i => orbit v (114245+i)) (Lift.period 15) (twice frame.unit) :=
  Completion.every (B:=227) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref17x761
