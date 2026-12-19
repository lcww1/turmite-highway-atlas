import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef14x687 188 0xd00e00f00000000100200300000100200300000100200000000000100200300000100000100000100000100000100200300000000000000000100200000100000100000100200000000100000000000000000100000100000000100200000000000100000000100200300000000000100200000000100000100000000100200300000000100000100200000000000000100200300400500600700000100000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 12 "" 16384 6097
#last_grid gridRef14x687 runRef14x687

namespace Ref14x687
def rule := Lift.literal 187 [12, 26, 40, 54, 68, 81, 82, 84, 92, 93, 94, 95, 98, 100, 101, 105, 106, 108, 110, 111, 114, 115, 116, 120, 121, 123, 124, 125, 128, 129, 131, 133, 134, 135, 136, 137, 139, 140, 143, 145, 147, 150, 151, 152, 153, 154, 158, 160, 162, 164, 166, 170, 171, 172, 175, 179, 183, 184]
def split : Second.Split 12 := ⟨5,2,1,4,8,11,rfl,rfl,rfl⟩
def frame : Frame := ⟨(24,-8),.east⟩
def schedule := 0xd00e00f00000000100200300000100200300000100200000000000100200300000100000100000100000100000100200300000000000000000100200000100000100000100200000000100000000000000000100000100000000100200000000000100000000100200300000000000100200000000100000100000000100200300000000100000100200000000000000100200300400500600700000100000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 188 schedule :=
  Lift.checked (k:=187) (rs:=[12, 26, 40, 54, 68, 81, 82, 84, 92, 93, 94, 95, 98, 100, 101, 105, 106, 108, 110, 111, 114, 115, 116, 120, 121, 123, 124, 125, 128, 129, 131, 133, 134, 135, 136, 137, 139, 140, 143, 145, 147, 150, 151, 152, 153, 154, 158, 160, 162, 164, 166, 170, 171, 172, 175, 179, 183, 184]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=187) (rs:=[12, 26, 40, 54, 68, 81, 82, 84, 92, 93, 94, 95, 98, 100, 101, 105, 106, 108, 110, 111, 114, 115, 116, 120, 121, 123, 124, 125, 128, 129, 131, 133, 134, 135, 136, 137, 139, 140, 143, 145, 147, 150, 151, 152, 153, 154, 158, 160, 162, 164, 166, 170, 171, 172, 175, 179, 183, 184]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 188 schedule 6097 (start 12) gridRef14x687 := runRef14x687

theorem grid : Lift.gate 188 27 12 frame split 59784
    (Carrier.stop 188 schedule gridRef14x687) = true := by decide +kernel

theorem entered : Lift.Entry rule 59784 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-8,-23,35,47⟩ 187 12 59784
    (Carrier.stop 188 schedule gridRef14x687) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 59784 ≤ 187 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 59784 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 184 [12, 26, 40, 54, 68, 81, 82, 84, 92, 93, 94, 95, 98, 100, 101, 105, 106, 108, 110, 111, 114, 115, 116, 120, 121, 123, 124, 125, 128, 129, 131, 133, 134, 135, 136, 137, 139, 140, 143, 145, 147, 150, 151, 152, 153, 154, 158, 160, 162, 164, 166, 170, 171, 172, 175, 179, 183, 184]

theorem transferred : RawEntry witness split 59784 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 59784 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 59784 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=59784) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (59784+i)) 1052 (2,-2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=59784) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 187 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 59784 frame ∧
      Highway (fun i => orbit v (59784+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=187) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref14x687
