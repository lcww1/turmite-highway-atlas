import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef16x1169 193 0xf01001101201300000100000000000100000000100200300000000100200000100200300400000000100200000000000000000000100200000000100000100000000000000000100200300400500000100200000000000000100000100200300400500000100200000100200300000100000000000100000000000100000000000000000000000100200000000000100000100000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e 14 "" 16384 9979
#last_grid gridRef16x1169 runRef16x1169

namespace Ref16x1169
def rule := Lift.literal 192 [14, 30, 46, 62, 78, 93, 94, 96, 98, 99, 100, 103, 104, 105, 106, 107, 108, 109, 111, 112, 113, 115, 116, 117, 119, 123, 126, 132, 134, 135, 136, 137, 140, 146, 147, 148, 149, 150, 152, 154, 155, 158, 159, 160, 161, 162, 163, 166, 167, 172, 175, 176, 180, 181, 183, 184, 185, 187]
def split : Second.Split 14 := ⟨5,12,14,6,0,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-6,-25),.south⟩
def schedule := 0xf01001101201300000100000000000100000000100200300000000100200000100200300400000000100200000000000000000000100200000000100000100000000000000000100200300400500000100200000000000000100000100200300400500000100200000100200300000100000000000100000000000100000000000000000000000100200000000000100000100000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e

theorem valid : Carrier.Law rule 193 schedule :=
  Lift.checked (k:=192) (rs:=[14, 30, 46, 62, 78, 93, 94, 96, 98, 99, 100, 103, 104, 105, 106, 107, 108, 109, 111, 112, 113, 115, 116, 117, 119, 123, 126, 132, 134, 135, 136, 137, 140, 146, 147, 148, 149, 150, 152, 154, 155, 158, 159, 160, 161, 162, 163, 166, 167, 172, 175, 176, 180, 181, 183, 184, 185, 187]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 14 rule :=
  Lift.compatible (k:=192) (rs:=[14, 30, 46, 62, 78, 93, 94, 96, 98, 99, 100, 103, 104, 105, 106, 107, 108, 109, 111, 112, 113, 115, 116, 117, 119, 123, 126, 132, 134, 135, 136, 137, 140, 146, 147, 148, 149, 150, 152, 154, 155, 158, 159, 160, 161, 162, 163, 166, 167, 172, 175, 176, 180, 181, 183, 184, 185, 187]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 193 schedule 9979 (start 14) gridRef16x1169 := runRef16x1169

theorem grid : Lift.gate 193 14 14 frame split 77899
    (Carrier.stop 193 schedule gridRef16x1169) = true := by decide +kernel

theorem entered : Lift.Entry rule 77899 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-10,-27,36,43⟩ 192 14 77899
    (Carrier.stop 193 schedule gridRef16x1169) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 77899 ≤ 192 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 77899 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 187 [14, 30, 46, 62, 78, 93, 94, 96, 98, 99, 100, 103, 104, 105, 106, 107, 108, 109, 111, 112, 113, 115, 116, 117, 119, 123, 126, 132, 134, 135, 136, 137, 140, 146, 147, 148, 149, 150, 152, 154, 155, 158, 159, 160, 161, 162, 163, 166, 167, 172, 175, 176, 180, 181, 183, 184, 185, 187]

theorem transferred : RawEntry witness split 77899 frame ∧ Lift.Compatible 14 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 77899 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 77899 (Lift.period 14) = turns split :=
  Lift.order (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=77899) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (77899+i)) 1212 (-2,-2) :=
  Lift.carried (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=77899) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 192 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 77899 frame ∧
      Highway (fun i => orbit v (77899+i)) (Lift.period 14) (twice frame.unit) :=
  Completion.every (B:=192) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref16x1169
