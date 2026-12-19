import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef14x685 257 0xd00e00f01001100000100000100200300000000100200300000000000100000000100000100000100000100200300000100200000000000000000100000100200300400500600700000000100000100200300000100000100000000000100200000100000100000000000000100000100000100200300400000100200000100000100200300000100000100200300000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100000100000100000100200000000100200000000100200300000000100200300000000100000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 25 "" 16384 15222
#last_grid gridRef14x685 runRef14x685

namespace Ref14x685
def rule := Lift.literal 256 [12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 90, 91, 95, 96, 99, 100, 103, 105, 107, 109, 123, 136, 149, 161, 165, 167, 171, 173, 176, 181, 183, 185, 186, 187, 188, 190, 192, 195, 196, 197, 199, 201, 205, 207, 208, 216, 218, 219, 220, 221, 222, 225, 229, 231, 233, 235, 236, 238, 239, 240, 244, 245, 249, 251]
def split : Second.Split 12 := ⟨5,2,3,4,8,9,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-14,14),.west⟩
def schedule := 0xd00e00f01001100000100000100200300000000100200300000000000100000000100000100000100000100200300000100200000000000000000100000100200300400500600700000000100000100200300000100000100000000000100200000100000100000000000000100000100000100200300400000100200000100000100200300000100000100200300000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100000100000100000100200000000100200000000100200300000000100200300000000100000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 257 schedule :=
  Lift.checked (k:=256) (rs:=[12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 90, 91, 95, 96, 99, 100, 103, 105, 107, 109, 123, 136, 149, 161, 165, 167, 171, 173, 176, 181, 183, 185, 186, 187, 188, 190, 192, 195, 196, 197, 199, 201, 205, 207, 208, 216, 218, 219, 220, 221, 222, 225, 229, 231, 233, 235, 236, 238, 239, 240, 244, 245, 249, 251]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=256) (rs:=[12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 90, 91, 95, 96, 99, 100, 103, 105, 107, 109, 123, 136, 149, 161, 165, 167, 171, 173, 176, 181, 183, 185, 186, 187, 188, 190, 192, 195, 196, 197, 199, 201, 205, 207, 208, 216, 218, 219, 220, 221, 222, 225, 229, 231, 233, 235, 236, 238, 239, 240, 244, 245, 249, 251]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 257 schedule 15222 (start 25) gridRef14x685 := runRef14x685

theorem grid : Lift.gate 257 19 25 frame split 122232
    (Carrier.stop 257 schedule gridRef14x685) = true := by decide +kernel

theorem entered : Lift.Entry rule 122232 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-21,-29,51,51⟩ 256 25 122232
    (Carrier.stop 257 schedule gridRef14x685) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 122232 ≤ 256 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 122232 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 251 [12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 90, 91, 95, 96, 99, 100, 103, 105, 107, 109, 123, 136, 149, 161, 165, 167, 171, 173, 176, 181, 183, 185, 186, 187, 188, 190, 192, 195, 196, 197, 199, 201, 205, 207, 208, 216, 218, 219, 220, 221, 222, 225, 229, 231, 233, 235, 236, 238, 239, 240, 244, 245, 249, 251]

theorem transferred : RawEntry witness split 122232 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 122232 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 122232 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=122232) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (122232+i)) 1052 (-2,2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=122232) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 256 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 122232 frame ∧
      Highway (fun i => orbit v (122232+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=256) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref14x685
