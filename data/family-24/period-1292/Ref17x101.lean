import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef17x101 248 0x1001100000100200000000000100000000100000100200300000100000100200300000100000000100000100200000100000100200300000100000000100000100000100000000000100200300000000000100000000000100200000100000100000100200000100200000100000100000000000000100000100200000000100000100200300400500600700000000000000000100200300400500600000100200300000000000100200300400500600000000100000100200000000100000000100200000100200300000000000100000000100000000100000000000000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f 19 "" 16384 14841
#last_grid gridRef17x101 runRef17x101

namespace Ref17x101
def rule := Lift.literal 247 [15, 32, 49, 66, 83, 99, 100, 101, 102, 103, 105, 106, 108, 109, 111, 112, 113, 117, 120, 121, 123, 124, 127, 129, 130, 137, 138, 139, 143, 150, 151, 152, 153, 154, 162, 164, 165, 168, 170, 171, 172, 173, 175, 177, 180, 183, 185, 187, 190, 191, 192, 194, 195, 196, 200, 201, 202, 204, 206, 208, 209, 211, 215, 217, 220, 222, 223, 225, 229, 231, 235, 237, 238, 240, 241, 242, 245]
def split : Second.Split 15 := ⟨12,7,10,0,6,5,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-2,-19),.south⟩
def schedule := 0x1001100000100200000000000100000000100000100200300000100000100200300000100000000100000100200000100000100200300000100000000100000100000100000000000100200300000000000100000000000100200000100000100000100200000100200000100000100000000000000100000100200000000100000100200300400500600700000000000000000100200300400500600000100200300000000000100200300400500600000000100000100200000000100000000100200000100200300000000000100000000100000000100000000000000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f

theorem valid : Carrier.Law rule 248 schedule :=
  Lift.checked (k:=247) (rs:=[15, 32, 49, 66, 83, 99, 100, 101, 102, 103, 105, 106, 108, 109, 111, 112, 113, 117, 120, 121, 123, 124, 127, 129, 130, 137, 138, 139, 143, 150, 151, 152, 153, 154, 162, 164, 165, 168, 170, 171, 172, 173, 175, 177, 180, 183, 185, 187, 190, 191, 192, 194, 195, 196, 200, 201, 202, 204, 206, 208, 209, 211, 215, 217, 220, 222, 223, 225, 229, 231, 235, 237, 238, 240, 241, 242, 245]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 15 rule :=
  Lift.compatible (k:=247) (rs:=[15, 32, 49, 66, 83, 99, 100, 101, 102, 103, 105, 106, 108, 109, 111, 112, 113, 117, 120, 121, 123, 124, 127, 129, 130, 137, 138, 139, 143, 150, 151, 152, 153, 154, 162, 164, 165, 168, 170, 171, 172, 173, 175, 177, 180, 183, 185, 187, 190, 191, 192, 194, 195, 196, 200, 201, 202, 204, 206, 208, 209, 211, 215, 217, 220, 222, 223, 225, 229, 231, 235, 237, 238, 240, 241, 242, 245]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 248 schedule 14841 (start 19) gridRef17x101 := runRef17x101

theorem grid : Lift.gate 248 14 19 frame split 114779
    (Carrier.stop 248 schedule gridRef17x101) = true := by decide +kernel

theorem entered : Lift.Entry rule 114779 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-15,-21,39,51⟩ 247 19 114779
    (Carrier.stop 248 schedule gridRef17x101) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 114779 ≤ 247 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 114779 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 245 [15, 32, 49, 66, 83, 99, 100, 101, 102, 103, 105, 106, 108, 109, 111, 112, 113, 117, 120, 121, 123, 124, 127, 129, 130, 137, 138, 139, 143, 150, 151, 152, 153, 154, 162, 164, 165, 168, 170, 171, 172, 173, 175, 177, 180, 183, 185, 187, 190, 191, 192, 194, 195, 196, 200, 201, 202, 204, 206, 208, 209, 211, 215, 217, 220, 222, 223, 225, 229, 231, 235, 237, 238, 240, 241, 242, 245]

theorem transferred : RawEntry witness split 114779 frame ∧ Lift.Compatible 15 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 114779 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 114779 (Lift.period 15) = turns split :=
  Lift.order (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=114779) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (114779+i)) 1292 (-2,-2) :=
  Lift.carried (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=114779) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 247 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 114779 frame ∧
      Highway (fun i => orbit v (114779+i)) (Lift.period 15) (twice frame.unit) :=
  Completion.every (B:=247) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref17x101
