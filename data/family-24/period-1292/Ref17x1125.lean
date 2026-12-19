import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef17x1125 221 0x1000000000000000100200000000100200000100000000000000100000100200300400500000100000100000100200300400000100200000000100200000100200000100000100000000000000100000100200000000100000100200300400500600700000000000000000100200300400500600000100200300000000000100200300400500600000000100000100200000000100000000100200000100200300000000000100000000100000000100000000000000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f 20 "" 16384 9547
#last_grid gridRef17x1125 runRef17x1125

namespace Ref17x1125
def rule := Lift.literal 220 [15, 32, 49, 66, 83, 99, 100, 101, 102, 103, 105, 106, 108, 109, 111, 112, 113, 117, 120, 121, 123, 124, 127, 129, 130, 137, 138, 139, 143, 150, 151, 152, 153, 154, 162, 164, 165, 168, 170, 171, 172, 173, 175, 177, 180, 183, 184, 187, 192, 194, 196, 202, 204, 205, 206, 207, 209, 212, 213, 216, 217, 218, 219]
def split : Second.Split 15 := ⟨7,13,10,5,0,5,rfl,rfl,rfl⟩
def frame : Frame := ⟨(0,-17),.south⟩
def schedule := 0x1000000000000000100200000000100200000100000000000000100000100200300400500000100000100000100200300400000100200000000100200000100200000100000100000000000000100000100200000000100000100200300400500600700000000000000000100200300400500600000100200300000000000100200300400500600000000100000100200000000100000000100200000100200300000000000100000000100000000100000000000000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f

theorem valid : Carrier.Law rule 221 schedule :=
  Lift.checked (k:=220) (rs:=[15, 32, 49, 66, 83, 99, 100, 101, 102, 103, 105, 106, 108, 109, 111, 112, 113, 117, 120, 121, 123, 124, 127, 129, 130, 137, 138, 139, 143, 150, 151, 152, 153, 154, 162, 164, 165, 168, 170, 171, 172, 173, 175, 177, 180, 183, 184, 187, 192, 194, 196, 202, 204, 205, 206, 207, 209, 212, 213, 216, 217, 218, 219]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 15 rule :=
  Lift.compatible (k:=220) (rs:=[15, 32, 49, 66, 83, 99, 100, 101, 102, 103, 105, 106, 108, 109, 111, 112, 113, 117, 120, 121, 123, 124, 127, 129, 130, 137, 138, 139, 143, 150, 151, 152, 153, 154, 162, 164, 165, 168, 170, 171, 172, 173, 175, 177, 180, 183, 184, 187, 192, 194, 196, 202, 204, 205, 206, 207, 209, 212, 213, 216, 217, 218, 219]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 221 schedule 9547 (start 20) gridRef17x1125 := runRef17x1125

theorem grid : Lift.gate 221 16 20 frame split 88527
    (Carrier.stop 221 schedule gridRef17x1125) = true := by decide +kernel

theorem entered : Lift.Entry rule 88527 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-16,-21,40,48⟩ 220 20 88527
    (Carrier.stop 221 schedule gridRef17x1125) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 88527 ≤ 220 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 88527 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 219 [15, 32, 49, 66, 83, 99, 100, 101, 102, 103, 105, 106, 108, 109, 111, 112, 113, 117, 120, 121, 123, 124, 127, 129, 130, 137, 138, 139, 143, 150, 151, 152, 153, 154, 162, 164, 165, 168, 170, 171, 172, 173, 175, 177, 180, 183, 184, 187, 192, 194, 196, 202, 204, 205, 206, 207, 209, 212, 213, 216, 217, 218, 219]

theorem transferred : RawEntry witness split 88527 frame ∧ Lift.Compatible 15 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 88527 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 88527 (Lift.period 15) = turns split :=
  Lift.order (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=88527) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (88527+i)) 1292 (-2,-2) :=
  Lift.carried (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=88527) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 220 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 88527 frame ∧
      Highway (fun i => orbit v (88527+i)) (Lift.period 15) (twice frame.unit) :=
  Completion.every (B:=220) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref17x1125
