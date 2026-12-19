import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef17x102 215 0x1000000100000100000100000100000100200300400000000000000100000000000000100200300000000000100200300000000100000100000000000100200300000000000100000100200000000100200000100000100200000000100200000100000000000000000100000000000100000100200000000100200300400000000100000100200000000100000000100200000100200300000000000100000000100000000100000000000000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f 21 "" 16384 11120
#last_grid gridRef17x102 runRef17x102

namespace Ref17x102
def rule := Lift.literal 214 [15, 32, 49, 66, 83, 99, 100, 101, 102, 103, 105, 106, 108, 109, 111, 112, 113, 117, 120, 121, 123, 124, 127, 129, 130, 135, 136, 139, 141, 142, 143, 145, 146, 147, 148, 149, 151, 154, 155, 158, 160, 163, 164, 167, 169, 170, 171, 175, 176, 177, 179, 181, 182, 186, 187, 188, 192, 193, 194, 195, 197, 198, 199, 200, 205, 207, 209, 211, 213]
def split : Second.Split 15 := ⟨12,7,9,0,6,6,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-3,-20),.south⟩
def schedule := 0x1000000100000100000100000100000100200300400000000000000100000000000000100200300000000000100200300000000100000100000000000100200300000000000100000100200000000100200000100000100200000000100200000100000000000000000100000000000100000100200000000100200300400000000100000100200000000100000000100200000100200300000000000100000000100000000100000000000000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f

theorem valid : Carrier.Law rule 215 schedule :=
  Lift.checked (k:=214) (rs:=[15, 32, 49, 66, 83, 99, 100, 101, 102, 103, 105, 106, 108, 109, 111, 112, 113, 117, 120, 121, 123, 124, 127, 129, 130, 135, 136, 139, 141, 142, 143, 145, 146, 147, 148, 149, 151, 154, 155, 158, 160, 163, 164, 167, 169, 170, 171, 175, 176, 177, 179, 181, 182, 186, 187, 188, 192, 193, 194, 195, 197, 198, 199, 200, 205, 207, 209, 211, 213]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 15 rule :=
  Lift.compatible (k:=214) (rs:=[15, 32, 49, 66, 83, 99, 100, 101, 102, 103, 105, 106, 108, 109, 111, 112, 113, 117, 120, 121, 123, 124, 127, 129, 130, 135, 136, 139, 141, 142, 143, 145, 146, 147, 148, 149, 151, 154, 155, 158, 160, 163, 164, 167, 169, 170, 171, 175, 176, 177, 179, 181, 182, 186, 187, 188, 192, 193, 194, 195, 197, 198, 199, 200, 205, 207, 209, 211, 213]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 215 schedule 11120 (start 21) gridRef17x102 := runRef17x102

theorem grid : Lift.gate 215 13 21 frame split 105725
    (Carrier.stop 215 schedule gridRef17x102) = true := by decide +kernel

theorem entered : Lift.Entry rule 105725 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-17,-21,42,50⟩ 214 21 105725
    (Carrier.stop 215 schedule gridRef17x102) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 105725 ≤ 214 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 105725 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 213 [15, 32, 49, 66, 83, 99, 100, 101, 102, 103, 105, 106, 108, 109, 111, 112, 113, 117, 120, 121, 123, 124, 127, 129, 130, 135, 136, 139, 141, 142, 143, 145, 146, 147, 148, 149, 151, 154, 155, 158, 160, 163, 164, 167, 169, 170, 171, 175, 176, 177, 179, 181, 182, 186, 187, 188, 192, 193, 194, 195, 197, 198, 199, 200, 205, 207, 209, 211, 213]

theorem transferred : RawEntry witness split 105725 frame ∧ Lift.Compatible 15 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 105725 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 105725 (Lift.period 15) = turns split :=
  Lift.order (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=105725) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (105725+i)) 1292 (-2,-2) :=
  Lift.carried (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=105725) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 214 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 105725 frame ∧
      Highway (fun i => orbit v (105725+i)) (Lift.period 15) (twice frame.unit) :=
  Completion.every (B:=214) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref17x102
