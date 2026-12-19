import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef14x315 263 0xd00000100200300400500000100200000100200300400000000100000100200000000100000000100200300000100000100000100200300000100200000000000000000100000100200300400500600700000000100000100200300000100000100000000000100200000100000100000000000000100000100000100200300400000100200000100000100200300000100000100200300000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100000100000100000100200000000100200000000100200300000000100200300000000100000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 26 "" 16384 16926
#last_grid gridRef14x315 runRef14x315

namespace Ref14x315
def rule := Lift.literal 262 [12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 90, 91, 95, 96, 99, 100, 103, 105, 107, 109, 123, 136, 149, 161, 165, 167, 171, 173, 176, 181, 183, 185, 186, 187, 188, 190, 192, 195, 196, 197, 199, 201, 205, 207, 208, 216, 218, 219, 220, 221, 222, 225, 229, 231, 233, 237, 238, 240, 241, 244, 246, 247, 252, 255, 261]
def split : Second.Split 12 := ⟨2,2,3,7,8,9,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-14,14),.west⟩
def schedule := 0xd00000100200300400500000100200000100200300400000000100000100200000000100000000100200300000100000100000100200300000100200000000000000000100000100200300400500600700000000100000100200300000100000100000000000100200000100000100000000000000100000100000100200300400000100200000100000100200300000100000100200300000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100000100000100000100200000000100200000000100200300000000100200300000000100000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 263 schedule :=
  Lift.checked (k:=262) (rs:=[12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 90, 91, 95, 96, 99, 100, 103, 105, 107, 109, 123, 136, 149, 161, 165, 167, 171, 173, 176, 181, 183, 185, 186, 187, 188, 190, 192, 195, 196, 197, 199, 201, 205, 207, 208, 216, 218, 219, 220, 221, 222, 225, 229, 231, 233, 237, 238, 240, 241, 244, 246, 247, 252, 255, 261]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=262) (rs:=[12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 90, 91, 95, 96, 99, 100, 103, 105, 107, 109, 123, 136, 149, 161, 165, 167, 171, 173, 176, 181, 183, 185, 186, 187, 188, 190, 192, 195, 196, 197, 199, 201, 205, 207, 208, 216, 218, 219, 220, 221, 222, 225, 229, 231, 233, 237, 238, 240, 241, 244, 246, 247, 252, 255, 261]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 263 schedule 16926 (start 26) gridRef14x315 := runRef14x315

theorem grid : Lift.gate 263 24 26 frame split 136480
    (Carrier.stop 263 schedule gridRef14x315) = true := by decide +kernel

theorem entered : Lift.Entry rule 136480 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-22,-33,51,60⟩ 262 26 136480
    (Carrier.stop 263 schedule gridRef14x315) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 136480 ≤ 262 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 136480 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 261 [12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 90, 91, 95, 96, 99, 100, 103, 105, 107, 109, 123, 136, 149, 161, 165, 167, 171, 173, 176, 181, 183, 185, 186, 187, 188, 190, 192, 195, 196, 197, 199, 201, 205, 207, 208, 216, 218, 219, 220, 221, 222, 225, 229, 231, 233, 237, 238, 240, 241, 244, 246, 247, 252, 255, 261]

theorem transferred : RawEntry witness split 136480 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 136480 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 136480 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=136480) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (136480+i)) 1052 (-2,2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=136480) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 262 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 136480 frame ∧
      Highway (fun i => orbit v (136480+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=262) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref14x315
