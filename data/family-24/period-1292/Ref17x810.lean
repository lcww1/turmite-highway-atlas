import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef17x810 240 0x1000000000100200000100200000100000100000100000100000000000000000000100200000000000000100200000000100200300400500600700000100200300400500600700000000000000100200300400000000100200000100200000100000100000000000000100000100200000000100000100200300400500600700000000000000000100200300400500600000100200300000000000100200300400500600000000100000100200000000100000000100200000100200300000000000100000000100000000100000000000000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f 20 "" 16384 15307
#last_grid gridRef17x810 runRef17x810

namespace Ref17x810
def rule := Lift.literal 239 [15, 32, 49, 66, 83, 99, 100, 101, 102, 103, 105, 106, 108, 109, 111, 112, 113, 117, 120, 121, 123, 124, 127, 129, 130, 137, 138, 139, 143, 150, 151, 152, 153, 154, 162, 164, 165, 168, 170, 171, 172, 173, 175, 177, 180, 183, 184, 189, 190, 191, 192, 200, 208, 209, 212, 213, 214, 215, 218, 219, 220, 221, 222, 223, 225, 227, 229, 231, 234, 237, 238]
def split : Second.Split 15 := ⟨3,8,10,9,5,5,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-2,-19),.south⟩
def schedule := 0x1000000000100200000100200000100000100000100000100000000000000000000100200000000000000100200000000100200300400500600700000100200300400500600700000000000000100200300400000000100200000100200000100000100000000000000100000100200000000100000100200300400500600700000000000000000100200300400500600000100200300000000000100200300400500600000000100000100200000000100000000100200000100200300000000000100000000100000000100000000000000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f

theorem valid : Carrier.Law rule 240 schedule :=
  Lift.checked (k:=239) (rs:=[15, 32, 49, 66, 83, 99, 100, 101, 102, 103, 105, 106, 108, 109, 111, 112, 113, 117, 120, 121, 123, 124, 127, 129, 130, 137, 138, 139, 143, 150, 151, 152, 153, 154, 162, 164, 165, 168, 170, 171, 172, 173, 175, 177, 180, 183, 184, 189, 190, 191, 192, 200, 208, 209, 212, 213, 214, 215, 218, 219, 220, 221, 222, 223, 225, 227, 229, 231, 234, 237, 238]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 15 rule :=
  Lift.compatible (k:=239) (rs:=[15, 32, 49, 66, 83, 99, 100, 101, 102, 103, 105, 106, 108, 109, 111, 112, 113, 117, 120, 121, 123, 124, 127, 129, 130, 137, 138, 139, 143, 150, 151, 152, 153, 154, 162, 164, 165, 168, 170, 171, 172, 173, 175, 177, 180, 183, 184, 189, 190, 191, 192, 200, 208, 209, 212, 213, 214, 215, 218, 219, 220, 221, 222, 223, 225, 227, 229, 231, 234, 237, 238]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 240 schedule 15307 (start 20) gridRef17x810 := runRef17x810

theorem grid : Lift.gate 240 14 20 frame split 113699
    (Carrier.stop 240 schedule gridRef17x810) = true := by decide +kernel

theorem entered : Lift.Entry rule 113699 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-16,-21,44,48⟩ 239 20 113699
    (Carrier.stop 240 schedule gridRef17x810) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 113699 ≤ 239 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 113699 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 238 [15, 32, 49, 66, 83, 99, 100, 101, 102, 103, 105, 106, 108, 109, 111, 112, 113, 117, 120, 121, 123, 124, 127, 129, 130, 137, 138, 139, 143, 150, 151, 152, 153, 154, 162, 164, 165, 168, 170, 171, 172, 173, 175, 177, 180, 183, 184, 189, 190, 191, 192, 200, 208, 209, 212, 213, 214, 215, 218, 219, 220, 221, 222, 223, 225, 227, 229, 231, 234, 237, 238]

theorem transferred : RawEntry witness split 113699 frame ∧ Lift.Compatible 15 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 113699 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 113699 (Lift.period 15) = turns split :=
  Lift.order (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=113699) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (113699+i)) 1292 (-2,-2) :=
  Lift.carried (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=113699) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 239 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 113699 frame ∧
      Highway (fun i => orbit v (113699+i)) (Lift.period 15) (twice frame.unit) :=
  Completion.every (B:=239) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref17x810
