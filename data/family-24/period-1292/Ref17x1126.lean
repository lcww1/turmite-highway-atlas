import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef17x1126 242 0x1001101201301401501601701801901a01b00000100200300400500600700800900a00b00c00d00e00f01000000000100200000100000000100000100000100200300000100000100200300400500600700800000100200300000000100000000100000000100200300000100000100200000000000000000000100000000000100200000000000000000000000000000000100000000000100000100200000000100200300400000000100000100200000000100000000100200000100200300000000000100000000100000000100000000000000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f 20 "" 16384 14416
#last_grid gridRef17x1126 runRef17x1126

namespace Ref17x1126
def rule := Lift.literal 241 [15, 32, 49, 66, 83, 99, 100, 101, 102, 103, 105, 106, 108, 109, 111, 112, 113, 117, 120, 121, 123, 124, 127, 129, 130, 135, 136, 139, 141, 142, 143, 145, 146, 147, 148, 149, 150, 151, 152, 153, 154, 157, 158, 159, 161, 162, 163, 164, 165, 166, 169, 171, 175, 176, 178, 179, 181, 182, 186, 195, 197, 201, 203, 205, 206, 208, 211, 212, 229]
def split : Second.Split 15 := ⟨7,13,9,5,0,6,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-1,-18),.south⟩
def schedule := 0x1001101201301401501601701801901a01b00000100200300400500600700800900a00b00c00d00e00f01000000000100200000100000000100000100000100200300000100000100200300400500600700800000100200300000000100000000100000000100200300000100000100200000000000000000000100000000000100200000000000000000000000000000000100000000000100000100200000000100200300400000000100000100200000000100000000100200000100200300000000000100000000100000000100000000000000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f

theorem valid : Carrier.Law rule 242 schedule :=
  Lift.checked (k:=241) (rs:=[15, 32, 49, 66, 83, 99, 100, 101, 102, 103, 105, 106, 108, 109, 111, 112, 113, 117, 120, 121, 123, 124, 127, 129, 130, 135, 136, 139, 141, 142, 143, 145, 146, 147, 148, 149, 150, 151, 152, 153, 154, 157, 158, 159, 161, 162, 163, 164, 165, 166, 169, 171, 175, 176, 178, 179, 181, 182, 186, 195, 197, 201, 203, 205, 206, 208, 211, 212, 229]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 15 rule :=
  Lift.compatible (k:=241) (rs:=[15, 32, 49, 66, 83, 99, 100, 101, 102, 103, 105, 106, 108, 109, 111, 112, 113, 117, 120, 121, 123, 124, 127, 129, 130, 135, 136, 139, 141, 142, 143, 145, 146, 147, 148, 149, 150, 151, 152, 153, 154, 157, 158, 159, 161, 162, 163, 164, 165, 166, 169, 171, 175, 176, 178, 179, 181, 182, 186, 195, 197, 201, 203, 205, 206, 208, 211, 212, 229]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 242 schedule 14416 (start 20) gridRef17x1126 := runRef17x1126

theorem grid : Lift.gate 242 13 20 frame split 99257
    (Carrier.stop 242 schedule gridRef17x1126) = true := by decide +kernel

theorem entered : Lift.Entry rule 99257 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-16,-19,44,47⟩ 241 20 99257
    (Carrier.stop 242 schedule gridRef17x1126) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 99257 ≤ 241 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 99257 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 213 [15, 32, 49, 66, 83, 99, 100, 101, 102, 103, 105, 106, 108, 109, 111, 112, 113, 117, 120, 121, 123, 124, 127, 129, 130, 135, 136, 139, 141, 142, 143, 145, 146, 147, 148, 149, 150, 151, 152, 153, 154, 157, 158, 159, 161, 162, 163, 164, 165, 166, 169, 171, 175, 176, 178, 179, 181, 182, 186, 195, 197, 201, 203, 205, 206, 208, 211, 212]

theorem transferred : RawEntry witness split 99257 frame ∧ Lift.Compatible 15 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 99257 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 99257 (Lift.period 15) = turns split :=
  Lift.order (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=99257) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (99257+i)) 1292 (-2,-2) :=
  Lift.carried (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=99257) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 241 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 99257 frame ∧
      Highway (fun i => orbit v (99257+i)) (Lift.period 15) (twice frame.unit) :=
  Completion.every (B:=241) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref17x1126
