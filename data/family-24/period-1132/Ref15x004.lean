import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x004 203 0xe00f00000100200000000000000000100000000100000100000000000100000000100000000100000000100200300400000100000000000000000000100200000000000000100000100200000100200300000000100000100000000100200300000000100000100000100000100200300400500000000100200000100000100000000000000100200300000000100200300400500600700800900a00000100000000000100000000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 22 "" 16384 8169
#last_grid gridRef15x004 runRef15x004

namespace Ref15x004
def rule := Lift.literal 202 [13, 28, 43, 58, 73, 90, 91, 92, 94, 95, 96, 98, 109, 110, 114, 115, 116, 117, 119, 121, 124, 125, 131, 133, 135, 137, 138, 142, 143, 145, 147, 148, 152, 155, 157, 158, 159, 160, 163, 164, 165, 166, 167, 168, 170, 175, 176, 178, 179, 181, 182, 184, 185, 186, 188, 190, 191, 193, 194, 195, 196, 197, 200]
def split : Second.Split 13 := ⟨10,11,9,0,0,4,rfl,rfl,rfl⟩
def frame : Frame := ⟨(21,2),.north⟩
def schedule := 0xe00f00000100200000000000000000100000000100000100000000000100000000100000000100000000100200300400000100000000000000000000100200000000000000100000100200000100200300000000100000100000000100200300000000100000100000100000100200300400500000000100200000100000100000000000000100200300000000100200300400500600700800900a00000100000000000100000000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 203 schedule :=
  Lift.checked (k:=202) (rs:=[13, 28, 43, 58, 73, 90, 91, 92, 94, 95, 96, 98, 109, 110, 114, 115, 116, 117, 119, 121, 124, 125, 131, 133, 135, 137, 138, 142, 143, 145, 147, 148, 152, 155, 157, 158, 159, 160, 163, 164, 165, 166, 167, 168, 170, 175, 176, 178, 179, 181, 182, 184, 185, 186, 188, 190, 191, 193, 194, 195, 196, 197, 200]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=202) (rs:=[13, 28, 43, 58, 73, 90, 91, 92, 94, 95, 96, 98, 109, 110, 114, 115, 116, 117, 119, 121, 124, 125, 131, 133, 135, 137, 138, 142, 143, 145, 147, 148, 152, 155, 157, 158, 159, 160, 163, 164, 165, 166, 167, 168, 170, 175, 176, 178, 179, 181, 182, 184, 185, 186, 188, 190, 191, 193, 194, 195, 196, 197, 200]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 203 schedule 8169 (start 22) gridRef15x004 := runRef15x004

theorem grid : Lift.gate 203 27 22 frame split 73405
    (Carrier.stop 203 schedule gridRef15x004) = true := by decide +kernel

theorem entered : Lift.Entry rule 73405 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-18,-25,43,43⟩ 202 22 73405
    (Carrier.stop 203 schedule gridRef15x004) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 73405 ≤ 202 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 73405 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 200 [13, 28, 43, 58, 73, 90, 91, 92, 94, 95, 96, 98, 109, 110, 114, 115, 116, 117, 119, 121, 124, 125, 131, 133, 135, 137, 138, 142, 143, 145, 147, 148, 152, 155, 157, 158, 159, 160, 163, 164, 165, 166, 167, 168, 170, 175, 176, 178, 179, 181, 182, 184, 185, 186, 188, 190, 191, 193, 194, 195, 196, 197, 200]

theorem transferred : RawEntry witness split 73405 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 73405 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 73405 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=73405) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (73405+i)) 1132 (2,2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=73405) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 202 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 73405 frame ∧
      Highway (fun i => orbit v (73405+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=202) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x004
