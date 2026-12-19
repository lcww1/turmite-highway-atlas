import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef17x757 231 0x1001100000000100000000100200300000100200000000000000000000100000000000000000000000100200300400000000100000000000000000100000000000000100200000000100200000100200000100000100000000000000100000100200000000100000100200300400500600700000000000000000100200300400500600000100200300000000000100200300400500600000000100000100200000000100000000100200000100200300000000000100000000100000000100000000000000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f 19 "" 16384 8311
#last_grid gridRef17x757 runRef17x757

namespace Ref17x757
def rule := Lift.literal 230 [15, 32, 49, 66, 83, 99, 100, 101, 102, 103, 105, 106, 108, 109, 111, 112, 113, 117, 120, 121, 123, 124, 127, 129, 130, 137, 138, 139, 143, 150, 151, 152, 153, 154, 162, 164, 165, 168, 170, 171, 172, 173, 175, 177, 180, 183, 184, 187, 188, 189, 190, 192, 193, 194, 195, 196, 198, 199, 204, 205, 206, 207, 208, 209, 210, 212, 213, 214, 215, 216, 217, 220, 224, 225, 227, 228]
def split : Second.Split 15 := ⟨9,8,10,3,5,5,rfl,rfl,rfl⟩
def frame : Frame := ⟨(0,-17),.south⟩
def schedule := 0x1001100000000100000000100200300000100200000000000000000000100000000000000000000000100200300400000000100000000000000000100000000000000100200000000100200000100200000100000100000000000000100000100200000000100000100200300400500600700000000000000000100200300400500600000100200300000000000100200300400500600000000100000100200000000100000000100200000100200300000000000100000000100000000100000000000000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f

theorem valid : Carrier.Law rule 231 schedule :=
  Lift.checked (k:=230) (rs:=[15, 32, 49, 66, 83, 99, 100, 101, 102, 103, 105, 106, 108, 109, 111, 112, 113, 117, 120, 121, 123, 124, 127, 129, 130, 137, 138, 139, 143, 150, 151, 152, 153, 154, 162, 164, 165, 168, 170, 171, 172, 173, 175, 177, 180, 183, 184, 187, 188, 189, 190, 192, 193, 194, 195, 196, 198, 199, 204, 205, 206, 207, 208, 209, 210, 212, 213, 214, 215, 216, 217, 220, 224, 225, 227, 228]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 15 rule :=
  Lift.compatible (k:=230) (rs:=[15, 32, 49, 66, 83, 99, 100, 101, 102, 103, 105, 106, 108, 109, 111, 112, 113, 117, 120, 121, 123, 124, 127, 129, 130, 137, 138, 139, 143, 150, 151, 152, 153, 154, 162, 164, 165, 168, 170, 171, 172, 173, 175, 177, 180, 183, 184, 187, 188, 189, 190, 192, 193, 194, 195, 196, 198, 199, 204, 205, 206, 207, 208, 209, 210, 212, 213, 214, 215, 216, 217, 220, 224, 225, 227, 228]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 231 schedule 8311 (start 19) gridRef17x757 := runRef17x757

theorem grid : Lift.gate 231 13 19 frame split 85483
    (Carrier.stop 231 schedule gridRef17x757) = true := by decide +kernel

theorem entered : Lift.Entry rule 85483 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-15,-18,50,46⟩ 230 19 85483
    (Carrier.stop 231 schedule gridRef17x757) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 85483 ≤ 230 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 85483 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 228 [15, 32, 49, 66, 83, 99, 100, 101, 102, 103, 105, 106, 108, 109, 111, 112, 113, 117, 120, 121, 123, 124, 127, 129, 130, 137, 138, 139, 143, 150, 151, 152, 153, 154, 162, 164, 165, 168, 170, 171, 172, 173, 175, 177, 180, 183, 184, 187, 188, 189, 190, 192, 193, 194, 195, 196, 198, 199, 204, 205, 206, 207, 208, 209, 210, 212, 213, 214, 215, 216, 217, 220, 224, 225, 227, 228]

theorem transferred : RawEntry witness split 85483 frame ∧ Lift.Compatible 15 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 85483 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 85483 (Lift.period 15) = turns split :=
  Lift.order (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=85483) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (85483+i)) 1292 (-2,-2) :=
  Lift.carried (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=85483) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 230 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 85483 frame ∧
      Highway (fun i => orbit v (85483+i)) (Lift.period 15) (twice frame.unit) :=
  Completion.every (B:=230) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref17x757
