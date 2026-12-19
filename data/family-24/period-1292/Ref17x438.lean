import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef17x438 220 0x1000000000000000100000000100000000000000100000100200300400000000100200000000100000000000000100200300400000000000100200300000000000000100000100000000000000100000100000100000000100000000100200300000000100200000100000000000000000100000000000100000100200000000100200300400000000100000100200000000100000000100200000100200300000000000100000000100000000100000000000000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f 20 "" 16384 6859
#last_grid gridRef17x438 runRef17x438

namespace Ref17x438
def rule := Lift.literal 219 [15, 32, 49, 66, 83, 99, 100, 101, 102, 103, 105, 106, 108, 109, 111, 112, 113, 117, 120, 121, 123, 124, 127, 129, 130, 135, 136, 139, 141, 142, 143, 145, 146, 147, 148, 149, 151, 154, 155, 159, 160, 162, 163, 165, 167, 169, 170, 171, 172, 174, 176, 177, 178, 179, 183, 184, 185, 190, 191, 192, 193, 195, 196, 199, 200, 205, 207, 208, 209, 210, 212, 213, 215, 216, 217, 218]
def split : Second.Split 15 := ⟨1,13,6,11,0,9,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-2,-19),.south⟩
def schedule := 0x1000000000000000100000000100000000000000100000100200300400000000100200000000100000000000000100200300400000000000100200300000000000000100000100000000000000100000100000100000000100000000100200300000000100200000100000000000000000100000000000100000100200000000100200300400000000100000100200000000100000000100200000100200300000000000100000000100000000100000000000000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f

theorem valid : Carrier.Law rule 220 schedule :=
  Lift.checked (k:=219) (rs:=[15, 32, 49, 66, 83, 99, 100, 101, 102, 103, 105, 106, 108, 109, 111, 112, 113, 117, 120, 121, 123, 124, 127, 129, 130, 135, 136, 139, 141, 142, 143, 145, 146, 147, 148, 149, 151, 154, 155, 159, 160, 162, 163, 165, 167, 169, 170, 171, 172, 174, 176, 177, 178, 179, 183, 184, 185, 190, 191, 192, 193, 195, 196, 199, 200, 205, 207, 208, 209, 210, 212, 213, 215, 216, 217, 218]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 15 rule :=
  Lift.compatible (k:=219) (rs:=[15, 32, 49, 66, 83, 99, 100, 101, 102, 103, 105, 106, 108, 109, 111, 112, 113, 117, 120, 121, 123, 124, 127, 129, 130, 135, 136, 139, 141, 142, 143, 145, 146, 147, 148, 149, 151, 154, 155, 159, 160, 162, 163, 165, 167, 169, 170, 171, 172, 174, 176, 177, 178, 179, 183, 184, 185, 190, 191, 192, 193, 195, 196, 199, 200, 205, 207, 208, 209, 210, 212, 213, 215, 216, 217, 218]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 220 schedule 6859 (start 20) gridRef17x438 := runRef17x438

theorem grid : Lift.gate 220 13 20 frame split 68179
    (Carrier.stop 220 schedule gridRef17x438) = true := by decide +kernel

theorem entered : Lift.Entry rule 68179 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-16,-20,35,43⟩ 219 20 68179
    (Carrier.stop 220 schedule gridRef17x438) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 68179 ≤ 219 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 68179 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 218 [15, 32, 49, 66, 83, 99, 100, 101, 102, 103, 105, 106, 108, 109, 111, 112, 113, 117, 120, 121, 123, 124, 127, 129, 130, 135, 136, 139, 141, 142, 143, 145, 146, 147, 148, 149, 151, 154, 155, 159, 160, 162, 163, 165, 167, 169, 170, 171, 172, 174, 176, 177, 178, 179, 183, 184, 185, 190, 191, 192, 193, 195, 196, 199, 200, 205, 207, 208, 209, 210, 212, 213, 215, 216, 217, 218]

theorem transferred : RawEntry witness split 68179 frame ∧ Lift.Compatible 15 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 68179 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 68179 (Lift.period 15) = turns split :=
  Lift.order (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=68179) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (68179+i)) 1292 (-2,-2) :=
  Lift.carried (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=68179) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 219 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 68179 frame ∧
      Highway (fun i => orbit v (68179+i)) (Lift.period 15) (twice frame.unit) :=
  Completion.every (B:=219) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref17x438
