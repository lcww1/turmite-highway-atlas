import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef17x786 229 0x1001101201301401501601701801901a01b01c01d01e01f02000000000100200300400000000000000000000000000100000100200000000000100200000000100000000000000000100000000000100000000100000100200300400000000100200000100000000100000100200000000100200000100000000000000000100000000000100000100200000000100200300400000000100000100200000000100000000100200000100200300000000000100000000100000000100000000000000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f 22 "" 16384 15445
#last_grid gridRef17x786 runRef17x786

namespace Ref17x786
def rule := Lift.literal 228 [15, 32, 49, 66, 83, 99, 100, 101, 102, 103, 105, 106, 108, 109, 111, 112, 113, 117, 120, 121, 123, 124, 127, 129, 130, 135, 136, 139, 141, 142, 143, 145, 146, 147, 148, 149, 151, 154, 155, 158, 160, 161, 163, 166, 167, 172, 174, 175, 177, 178, 179, 181, 182, 183, 184, 185, 187, 188, 191, 192, 193, 196, 198, 199, 200, 201, 202, 203, 204, 205, 210, 211]
def split : Second.Split 15 := ⟨3,7,2,9,6,13,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-4,-21),.south⟩
def schedule := 0x1001101201301401501601701801901a01b01c01d01e01f02000000000100200300400000000000000000000000000100000100200000000000100200000000100000000000000000100000000000100000000100000100200300400000000100200000100000000100000100200000000100200000100000000000000000100000000000100000100200000000100200300400000000100000100200000000100000000100200000100200300000000000100000000100000000100000000000000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f

theorem valid : Carrier.Law rule 229 schedule :=
  Lift.checked (k:=228) (rs:=[15, 32, 49, 66, 83, 99, 100, 101, 102, 103, 105, 106, 108, 109, 111, 112, 113, 117, 120, 121, 123, 124, 127, 129, 130, 135, 136, 139, 141, 142, 143, 145, 146, 147, 148, 149, 151, 154, 155, 158, 160, 161, 163, 166, 167, 172, 174, 175, 177, 178, 179, 181, 182, 183, 184, 185, 187, 188, 191, 192, 193, 196, 198, 199, 200, 201, 202, 203, 204, 205, 210, 211]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 15 rule :=
  Lift.compatible (k:=228) (rs:=[15, 32, 49, 66, 83, 99, 100, 101, 102, 103, 105, 106, 108, 109, 111, 112, 113, 117, 120, 121, 123, 124, 127, 129, 130, 135, 136, 139, 141, 142, 143, 145, 146, 147, 148, 149, 151, 154, 155, 158, 160, 161, 163, 166, 167, 172, 174, 175, 177, 178, 179, 181, 182, 183, 184, 185, 187, 188, 191, 192, 193, 196, 198, 199, 200, 201, 202, 203, 204, 205, 210, 211]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 229 schedule 15445 (start 22) gridRef17x786 := runRef17x786

theorem grid : Lift.gate 229 13 22 frame split 111895
    (Carrier.stop 229 schedule gridRef17x786) = true := by decide +kernel

theorem entered : Lift.Entry rule 111895 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-18,-22,41,52⟩ 228 22 111895
    (Carrier.stop 229 schedule gridRef17x786) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 111895 ≤ 228 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 111895 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 212 [15, 32, 49, 66, 83, 99, 100, 101, 102, 103, 105, 106, 108, 109, 111, 112, 113, 117, 120, 121, 123, 124, 127, 129, 130, 135, 136, 139, 141, 142, 143, 145, 146, 147, 148, 149, 151, 154, 155, 158, 160, 161, 163, 166, 167, 172, 174, 175, 177, 178, 179, 181, 182, 183, 184, 185, 187, 188, 191, 192, 193, 196, 198, 199, 200, 201, 202, 203, 204, 205, 210, 211]

theorem transferred : RawEntry witness split 111895 frame ∧ Lift.Compatible 15 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 111895 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 111895 (Lift.period 15) = turns split :=
  Lift.order (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=111895) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (111895+i)) 1292 (-2,-2) :=
  Lift.carried (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=111895) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 228 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 111895 frame ∧
      Highway (fun i => orbit v (111895+i)) (Lift.period 15) (twice frame.unit) :=
  Completion.every (B:=228) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref17x786
