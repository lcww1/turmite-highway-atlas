import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef17x854 229 0x1000000100000100000100000100000100000000100000000000100000000100200300400500000000000100000100200000100200000000100000100000000100200000100000100200300400000100000000100000100200300400000000100200000100000000100000100200000000100200000100000000000000000100000000000100000100200000000100200300400000000100000100200000000100000000100200000100200300000000000100000000100000000100000000000000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f 22 "" 16384 16831
#last_grid gridRef17x854 runRef17x854

namespace Ref17x854
def rule := Lift.literal 228 [15, 32, 49, 66, 83, 99, 100, 101, 102, 103, 105, 106, 108, 109, 111, 112, 113, 117, 120, 121, 123, 124, 127, 129, 130, 135, 136, 139, 141, 142, 143, 145, 146, 147, 148, 149, 151, 154, 155, 158, 160, 161, 163, 166, 167, 172, 174, 175, 177, 182, 184, 187, 188, 190, 192, 193, 196, 199, 201, 202, 203, 209, 210, 212, 213, 214, 216, 217, 219, 221, 223, 225, 227]
def split : Second.Split 15 := ⟨3,11,6,9,2,9,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-4,-21),.south⟩
def schedule := 0x1000000100000100000100000100000100000000100000000000100000000100200300400500000000000100000100200000100200000000100000100000000100200000100000100200300400000100000000100000100200300400000000100200000100000000100000100200000000100200000100000000000000000100000000000100000100200000000100200300400000000100000100200000000100000000100200000100200300000000000100000000100000000100000000000000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f

theorem valid : Carrier.Law rule 229 schedule :=
  Lift.checked (k:=228) (rs:=[15, 32, 49, 66, 83, 99, 100, 101, 102, 103, 105, 106, 108, 109, 111, 112, 113, 117, 120, 121, 123, 124, 127, 129, 130, 135, 136, 139, 141, 142, 143, 145, 146, 147, 148, 149, 151, 154, 155, 158, 160, 161, 163, 166, 167, 172, 174, 175, 177, 182, 184, 187, 188, 190, 192, 193, 196, 199, 201, 202, 203, 209, 210, 212, 213, 214, 216, 217, 219, 221, 223, 225, 227]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 15 rule :=
  Lift.compatible (k:=228) (rs:=[15, 32, 49, 66, 83, 99, 100, 101, 102, 103, 105, 106, 108, 109, 111, 112, 113, 117, 120, 121, 123, 124, 127, 129, 130, 135, 136, 139, 141, 142, 143, 145, 146, 147, 148, 149, 151, 154, 155, 158, 160, 161, 163, 166, 167, 172, 174, 175, 177, 182, 184, 187, 188, 190, 192, 193, 196, 199, 201, 202, 203, 209, 210, 212, 213, 214, 216, 217, 219, 221, 223, 225, 227]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 229 schedule 16831 (start 22) gridRef17x854 := runRef17x854

theorem grid : Lift.gate 229 13 22 frame split 115655
    (Carrier.stop 229 schedule gridRef17x854) = true := by decide +kernel

theorem entered : Lift.Entry rule 115655 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-18,-22,42,50⟩ 228 22 115655
    (Carrier.stop 229 schedule gridRef17x854) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 115655 ≤ 228 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 115655 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 227 [15, 32, 49, 66, 83, 99, 100, 101, 102, 103, 105, 106, 108, 109, 111, 112, 113, 117, 120, 121, 123, 124, 127, 129, 130, 135, 136, 139, 141, 142, 143, 145, 146, 147, 148, 149, 151, 154, 155, 158, 160, 161, 163, 166, 167, 172, 174, 175, 177, 182, 184, 187, 188, 190, 192, 193, 196, 199, 201, 202, 203, 209, 210, 212, 213, 214, 216, 217, 219, 221, 223, 225, 227]

theorem transferred : RawEntry witness split 115655 frame ∧ Lift.Compatible 15 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 115655 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 115655 (Lift.period 15) = turns split :=
  Lift.order (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=115655) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (115655+i)) 1292 (-2,-2) :=
  Lift.carried (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=115655) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 228 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 115655 frame ∧
      Highway (fun i => orbit v (115655+i)) (Lift.period 15) (twice frame.unit) :=
  Completion.every (B:=228) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref17x854
