import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef17x070 217 0x1001100000000000100200000100200000000000000100000100200300400500600000100200300400000000100200300400000000100200000100200000000100200300000000000100000100200000000100200000100000100200000000100200000100000000000000000100000000000100000100200000000100200300400000000100000100200000000100000000100200000100200300000000000100000000100000000100000000000000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f 22 "" 16384 11077
#last_grid gridRef17x070 runRef17x070

namespace Ref17x070
def rule := Lift.literal 216 [15, 32, 49, 66, 83, 99, 100, 101, 102, 103, 105, 106, 108, 109, 111, 112, 113, 117, 120, 121, 123, 124, 127, 129, 130, 135, 136, 139, 141, 142, 143, 145, 146, 147, 148, 149, 151, 154, 155, 158, 160, 163, 164, 167, 169, 170, 171, 175, 176, 179, 182, 183, 188, 189, 194, 201, 203, 204, 205, 206, 209, 212, 213, 214]
def split : Second.Split 15 := ⟨0,4,6,12,9,9,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-2,-19),.south⟩
def schedule := 0x1001100000000000100200000100200000000000000100000100200300400500600000100200300400000000100200300400000000100200000100200000000100200300000000000100000100200000000100200000100000100200000000100200000100000000000000000100000000000100000100200000000100200300400000000100000100200000000100000000100200000100200300000000000100000000100000000100000000000000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f

theorem valid : Carrier.Law rule 217 schedule :=
  Lift.checked (k:=216) (rs:=[15, 32, 49, 66, 83, 99, 100, 101, 102, 103, 105, 106, 108, 109, 111, 112, 113, 117, 120, 121, 123, 124, 127, 129, 130, 135, 136, 139, 141, 142, 143, 145, 146, 147, 148, 149, 151, 154, 155, 158, 160, 163, 164, 167, 169, 170, 171, 175, 176, 179, 182, 183, 188, 189, 194, 201, 203, 204, 205, 206, 209, 212, 213, 214]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 15 rule :=
  Lift.compatible (k:=216) (rs:=[15, 32, 49, 66, 83, 99, 100, 101, 102, 103, 105, 106, 108, 109, 111, 112, 113, 117, 120, 121, 123, 124, 127, 129, 130, 135, 136, 139, 141, 142, 143, 145, 146, 147, 148, 149, 151, 154, 155, 158, 160, 163, 164, 167, 169, 170, 171, 175, 176, 179, 182, 183, 188, 189, 194, 201, 203, 204, 205, 206, 209, 212, 213, 214]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 217 schedule 11077 (start 22) gridRef17x070 := runRef17x070

theorem grid : Lift.gate 217 13 22 frame split 107979
    (Carrier.stop 217 schedule gridRef17x070) = true := by decide +kernel

theorem entered : Lift.Entry rule 107979 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-18,-20,45,54⟩ 216 22 107979
    (Carrier.stop 217 schedule gridRef17x070) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 107979 ≤ 216 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 107979 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 214 [15, 32, 49, 66, 83, 99, 100, 101, 102, 103, 105, 106, 108, 109, 111, 112, 113, 117, 120, 121, 123, 124, 127, 129, 130, 135, 136, 139, 141, 142, 143, 145, 146, 147, 148, 149, 151, 154, 155, 158, 160, 163, 164, 167, 169, 170, 171, 175, 176, 179, 182, 183, 188, 189, 194, 201, 203, 204, 205, 206, 209, 212, 213, 214]

theorem transferred : RawEntry witness split 107979 frame ∧ Lift.Compatible 15 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 107979 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 107979 (Lift.period 15) = turns split :=
  Lift.order (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=107979) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (107979+i)) 1292 (-2,-2) :=
  Lift.carried (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=107979) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 216 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 107979 frame ∧
      Highway (fun i => orbit v (107979+i)) (Lift.period 15) (twice frame.unit) :=
  Completion.every (B:=216) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref17x070
