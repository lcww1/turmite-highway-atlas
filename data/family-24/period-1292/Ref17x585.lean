import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef17x585 232 0x1001100000100000100000100000100000000000000000000000000000100000000100200000100000000100000100000000100000000000100000000100200300000100000100200000100200300400500600700800900000000000000000100000100000100000000100000000100200300000000100200000100000000000000000100000000000100000100200000000100200300400000000100000100200000000100000000100200000100200300000000000100000000100000000100000000000000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f 25 "" 16384 9739
#last_grid gridRef17x585 runRef17x585

namespace Ref17x585
def rule := Lift.literal 231 [15, 32, 49, 66, 83, 99, 100, 101, 102, 103, 105, 106, 108, 109, 111, 112, 113, 117, 120, 121, 123, 124, 127, 129, 130, 135, 136, 139, 141, 142, 143, 145, 146, 147, 148, 149, 151, 154, 155, 159, 160, 162, 163, 165, 167, 169, 170, 171, 172, 173, 183, 186, 188, 192, 193, 195, 196, 197, 199, 200, 202, 204, 205, 207, 210, 211, 213, 214, 215, 216, 217, 218, 219, 220, 221, 223, 225, 227, 229]
def split : Second.Split 15 := ⟨10,5,6,2,8,9,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-2,-19),.south⟩
def schedule := 0x1001100000100000100000100000100000000000000000000000000000100000000100200000100000000100000100000000100000000000100000000100200300000100000100200000100200300400500600700800900000000000000000100000100000100000000100000000100200300000000100200000100000000000000000100000000000100000100200000000100200300400000000100000100200000000100000000100200000100200300000000000100000000100000000100000000000000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f

theorem valid : Carrier.Law rule 232 schedule :=
  Lift.checked (k:=231) (rs:=[15, 32, 49, 66, 83, 99, 100, 101, 102, 103, 105, 106, 108, 109, 111, 112, 113, 117, 120, 121, 123, 124, 127, 129, 130, 135, 136, 139, 141, 142, 143, 145, 146, 147, 148, 149, 151, 154, 155, 159, 160, 162, 163, 165, 167, 169, 170, 171, 172, 173, 183, 186, 188, 192, 193, 195, 196, 197, 199, 200, 202, 204, 205, 207, 210, 211, 213, 214, 215, 216, 217, 218, 219, 220, 221, 223, 225, 227, 229]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 15 rule :=
  Lift.compatible (k:=231) (rs:=[15, 32, 49, 66, 83, 99, 100, 101, 102, 103, 105, 106, 108, 109, 111, 112, 113, 117, 120, 121, 123, 124, 127, 129, 130, 135, 136, 139, 141, 142, 143, 145, 146, 147, 148, 149, 151, 154, 155, 159, 160, 162, 163, 165, 167, 169, 170, 171, 172, 173, 183, 186, 188, 192, 193, 195, 196, 197, 199, 200, 202, 204, 205, 207, 210, 211, 213, 214, 215, 216, 217, 218, 219, 220, 221, 223, 225, 227, 229]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 232 schedule 9739 (start 25) gridRef17x585 := runRef17x585

theorem grid : Lift.gate 232 13 25 frame split 80835
    (Carrier.stop 232 schedule gridRef17x585) = true := by decide +kernel

theorem entered : Lift.Entry rule 80835 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-21,-20,40,45⟩ 231 25 80835
    (Carrier.stop 232 schedule gridRef17x585) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 80835 ≤ 231 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 80835 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 229 [15, 32, 49, 66, 83, 99, 100, 101, 102, 103, 105, 106, 108, 109, 111, 112, 113, 117, 120, 121, 123, 124, 127, 129, 130, 135, 136, 139, 141, 142, 143, 145, 146, 147, 148, 149, 151, 154, 155, 159, 160, 162, 163, 165, 167, 169, 170, 171, 172, 173, 183, 186, 188, 192, 193, 195, 196, 197, 199, 200, 202, 204, 205, 207, 210, 211, 213, 214, 215, 216, 217, 218, 219, 220, 221, 223, 225, 227, 229]

theorem transferred : RawEntry witness split 80835 frame ∧ Lift.Compatible 15 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 80835 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 80835 (Lift.period 15) = turns split :=
  Lift.order (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=80835) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (80835+i)) 1292 (-2,-2) :=
  Lift.carried (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=80835) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 231 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 80835 frame ∧
      Highway (fun i => orbit v (80835+i)) (Lift.period 15) (twice frame.unit) :=
  Completion.every (B:=231) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref17x585
