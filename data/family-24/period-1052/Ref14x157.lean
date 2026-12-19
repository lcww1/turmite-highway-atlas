import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef14x157 189 0xd00e00f01000000100200000100200000100200000100000000000000100000000100000100000100000000100000000000000100200000100200000000000100200000100200000100000100200300000000100000000100000000000100000000100000000100000000000100200000100200300000000100200300400000100000100200300000100000100200300400500600000000100200300400000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 11 "" 16384 2310
#last_grid gridRef14x157 runRef14x157

namespace Ref14x157
def rule := Lift.literal 188 [12, 26, 40, 54, 68, 81, 82, 83, 88, 89, 96, 98, 102, 104, 109, 110, 114, 117, 118, 119, 121, 122, 124, 125, 127, 128, 129, 131, 132, 134, 135, 139, 141, 144, 147, 148, 149, 152, 155, 156, 157, 158, 160, 161, 163, 165, 167, 168, 170, 171, 172, 173, 175, 178, 181, 184]
def split : Second.Split 12 := ⟨1,1,1,8,9,11,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-3,-20),.south⟩
def schedule := 0xd00e00f01000000100200000100200000100200000100000000000000100000000100000100000100000000100000000000000100200000100200000000000100200000100200000100000100200300000000100000000100000000000100000000100000000100000000000100200000100200300000000100200300400000100000100200300000100000100200300400500600000000100200300400000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 189 schedule :=
  Lift.checked (k:=188) (rs:=[12, 26, 40, 54, 68, 81, 82, 83, 88, 89, 96, 98, 102, 104, 109, 110, 114, 117, 118, 119, 121, 122, 124, 125, 127, 128, 129, 131, 132, 134, 135, 139, 141, 144, 147, 148, 149, 152, 155, 156, 157, 158, 160, 161, 163, 165, 167, 168, 170, 171, 172, 173, 175, 178, 181, 184]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=188) (rs:=[12, 26, 40, 54, 68, 81, 82, 83, 88, 89, 96, 98, 102, 104, 109, 110, 114, 117, 118, 119, 121, 122, 124, 125, 127, 128, 129, 131, 132, 134, 135, 139, 141, 144, 147, 148, 149, 152, 155, 156, 157, 158, 160, 161, 163, 165, 167, 168, 170, 171, 172, 173, 175, 178, 181, 184]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 189 schedule 2310 (start 11) gridRef14x157 := runRef14x157

theorem grid : Lift.gate 189 13 11 frame split 22721
    (Carrier.stop 189 schedule gridRef14x157) = true := by decide +kernel

theorem entered : Lift.Entry rule 22721 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-7,-21,23,29⟩ 188 11 22721
    (Carrier.stop 189 schedule gridRef14x157) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 22721 ≤ 188 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 22721 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 184 [12, 26, 40, 54, 68, 81, 82, 83, 88, 89, 96, 98, 102, 104, 109, 110, 114, 117, 118, 119, 121, 122, 124, 125, 127, 128, 129, 131, 132, 134, 135, 139, 141, 144, 147, 148, 149, 152, 155, 156, 157, 158, 160, 161, 163, 165, 167, 168, 170, 171, 172, 173, 175, 178, 181, 184]

theorem transferred : RawEntry witness split 22721 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 22721 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 22721 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=22721) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (22721+i)) 1052 (-2,-2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=22721) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 188 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 22721 frame ∧
      Highway (fun i => orbit v (22721+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=188) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref14x157
