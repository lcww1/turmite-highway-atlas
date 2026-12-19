import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef17x729 217 0x1000000100000000000100200000100000000000100200000100200300400500600000100200300400000000100200300400000000100200000100200000000100200300000000000100000100200000000100200000100000100200000000100200000100000000000000000100000000000100000100200000000100200300400000000100000100200000000100000000100200000100200300000000000100000000100000000100000000000000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f 21 "" 16384 10944
#last_grid gridRef17x729 runRef17x729

namespace Ref17x729
def rule := Lift.literal 216 [15, 32, 49, 66, 83, 99, 100, 101, 102, 103, 105, 106, 108, 109, 111, 112, 113, 117, 120, 121, 123, 124, 127, 129, 130, 135, 136, 139, 141, 142, 143, 145, 146, 147, 148, 149, 151, 154, 155, 158, 160, 163, 164, 167, 169, 170, 171, 175, 176, 179, 182, 183, 188, 189, 194, 201, 204, 205, 206, 208, 211, 212, 213, 215]
def split : Second.Split 15 := ⟨3,3,9,9,10,6,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-3,-20),.south⟩
def schedule := 0x1000000100000000000100200000100000000000100200000100200300400500600000100200300400000000100200300400000000100200000100200000000100200300000000000100000100200000000100200000100000100200000000100200000100000000000000000100000000000100000100200000000100200300400000000100000100200000000100000000100200000100200300000000000100000000100000000100000000000000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f

theorem valid : Carrier.Law rule 217 schedule :=
  Lift.checked (k:=216) (rs:=[15, 32, 49, 66, 83, 99, 100, 101, 102, 103, 105, 106, 108, 109, 111, 112, 113, 117, 120, 121, 123, 124, 127, 129, 130, 135, 136, 139, 141, 142, 143, 145, 146, 147, 148, 149, 151, 154, 155, 158, 160, 163, 164, 167, 169, 170, 171, 175, 176, 179, 182, 183, 188, 189, 194, 201, 204, 205, 206, 208, 211, 212, 213, 215]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 15 rule :=
  Lift.compatible (k:=216) (rs:=[15, 32, 49, 66, 83, 99, 100, 101, 102, 103, 105, 106, 108, 109, 111, 112, 113, 117, 120, 121, 123, 124, 127, 129, 130, 135, 136, 139, 141, 142, 143, 145, 146, 147, 148, 149, 151, 154, 155, 158, 160, 163, 164, 167, 169, 170, 171, 175, 176, 179, 182, 183, 188, 189, 194, 201, 204, 205, 206, 208, 211, 212, 213, 215]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 217 schedule 10944 (start 21) gridRef17x729 := runRef17x729

theorem grid : Lift.gate 217 13 21 frame split 103669
    (Carrier.stop 217 schedule gridRef17x729) = true := by decide +kernel

theorem entered : Lift.Entry rule 103669 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-17,-21,44,55⟩ 216 21 103669
    (Carrier.stop 217 schedule gridRef17x729) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 103669 ≤ 216 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 103669 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 215 [15, 32, 49, 66, 83, 99, 100, 101, 102, 103, 105, 106, 108, 109, 111, 112, 113, 117, 120, 121, 123, 124, 127, 129, 130, 135, 136, 139, 141, 142, 143, 145, 146, 147, 148, 149, 151, 154, 155, 158, 160, 163, 164, 167, 169, 170, 171, 175, 176, 179, 182, 183, 188, 189, 194, 201, 204, 205, 206, 208, 211, 212, 213, 215]

theorem transferred : RawEntry witness split 103669 frame ∧ Lift.Compatible 15 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 103669 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 103669 (Lift.period 15) = turns split :=
  Lift.order (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=103669) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (103669+i)) 1292 (-2,-2) :=
  Lift.carried (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=103669) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 216 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 103669 frame ∧
      Highway (fun i => orbit v (103669+i)) (Lift.period 15) (twice frame.unit) :=
  Completion.every (B:=216) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref17x729
