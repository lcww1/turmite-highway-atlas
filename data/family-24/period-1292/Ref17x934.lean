import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef17x934 238 0x1000000000100200000000100000000000100000100200000000100000000100000000100200000000100200000100200300400000100000000000100000000100000100000000000000000100200000000100200000000000000100000100000100200000100000000000100200000100000100000000100200300000000100200000100000000000000000100000000000100000100200000000100200300400000000100000100200000000100000000100200000100200300000000000100000000100000000100000000000000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f 23 "" 16384 24216
#last_grid gridRef17x934 runRef17x934

namespace Ref17x934
def rule := Lift.literal 237 [15, 32, 49, 66, 83, 99, 100, 101, 102, 103, 105, 106, 108, 109, 111, 112, 113, 117, 120, 121, 123, 124, 127, 129, 130, 135, 136, 139, 141, 142, 143, 145, 146, 147, 148, 149, 151, 154, 155, 159, 160, 162, 164, 167, 168, 169, 171, 174, 176, 178, 179, 180, 181, 184, 185, 188, 189, 190, 191, 192, 194, 196, 197, 199, 200, 201, 203, 208, 211, 212, 215, 216, 218, 219, 221, 222, 225, 227, 228, 229, 231, 232, 235, 236]
def split : Second.Split 15 := ⟨8,11,9,4,2,6,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-3,-20),.south⟩
def schedule := 0x1000000000100200000000100000000000100000100200000000100000000100000000100200000000100200000100200300400000100000000000100000000100000100000000000000000100200000000100200000000000000100000100000100200000100000000000100200000100000100000000100200300000000100200000100000000000000000100000000000100000100200000000100200300400000000100000100200000000100000000100200000100200300000000000100000000100000000100000000000000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f

theorem valid : Carrier.Law rule 238 schedule :=
  Lift.checked (k:=237) (rs:=[15, 32, 49, 66, 83, 99, 100, 101, 102, 103, 105, 106, 108, 109, 111, 112, 113, 117, 120, 121, 123, 124, 127, 129, 130, 135, 136, 139, 141, 142, 143, 145, 146, 147, 148, 149, 151, 154, 155, 159, 160, 162, 164, 167, 168, 169, 171, 174, 176, 178, 179, 180, 181, 184, 185, 188, 189, 190, 191, 192, 194, 196, 197, 199, 200, 201, 203, 208, 211, 212, 215, 216, 218, 219, 221, 222, 225, 227, 228, 229, 231, 232, 235, 236]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 15 rule :=
  Lift.compatible (k:=237) (rs:=[15, 32, 49, 66, 83, 99, 100, 101, 102, 103, 105, 106, 108, 109, 111, 112, 113, 117, 120, 121, 123, 124, 127, 129, 130, 135, 136, 139, 141, 142, 143, 145, 146, 147, 148, 149, 151, 154, 155, 159, 160, 162, 164, 167, 168, 169, 171, 174, 176, 178, 179, 180, 181, 184, 185, 188, 189, 190, 191, 192, 194, 196, 197, 199, 200, 201, 203, 208, 211, 212, 215, 216, 218, 219, 221, 222, 225, 227, 228, 229, 231, 232, 235, 236]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 238 schedule 24216 (start 23) gridRef17x934 := runRef17x934

theorem grid : Lift.gate 238 15 23 frame split 148985
    (Carrier.stop 238 schedule gridRef17x934) = true := by decide +kernel

theorem entered : Lift.Entry rule 148985 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-19,-23,45,55⟩ 237 23 148985
    (Carrier.stop 238 schedule gridRef17x934) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 148985 ≤ 237 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 148985 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 236 [15, 32, 49, 66, 83, 99, 100, 101, 102, 103, 105, 106, 108, 109, 111, 112, 113, 117, 120, 121, 123, 124, 127, 129, 130, 135, 136, 139, 141, 142, 143, 145, 146, 147, 148, 149, 151, 154, 155, 159, 160, 162, 164, 167, 168, 169, 171, 174, 176, 178, 179, 180, 181, 184, 185, 188, 189, 190, 191, 192, 194, 196, 197, 199, 200, 201, 203, 208, 211, 212, 215, 216, 218, 219, 221, 222, 225, 227, 228, 229, 231, 232, 235, 236]

theorem transferred : RawEntry witness split 148985 frame ∧ Lift.Compatible 15 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 148985 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 148985 (Lift.period 15) = turns split :=
  Lift.order (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=148985) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (148985+i)) 1292 (-2,-2) :=
  Lift.carried (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=148985) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 237 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 148985 frame ∧
      Highway (fun i => orbit v (148985+i)) (Lift.period 15) (twice frame.unit) :=
  Completion.every (B:=237) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref17x934
