import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef14x393 236 0xd00000100000100000100000000100000000000100200300400000100000000000000100000100000100200000000000000000100200300400000000100000100000100200000100200000000100200300000100200300400000100200000100000100200300000100000100200300000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100000100000100000100200000000100200000000100200300000000100200300000000100000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 21 "" 16384 11315
#last_grid gridRef14x393 runRef14x393

namespace Ref14x393
def rule := Lift.literal 235 [12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 90, 91, 95, 96, 99, 100, 103, 105, 107, 109, 123, 136, 149, 161, 165, 167, 171, 173, 176, 181, 185, 186, 189, 192, 194, 196, 197, 202, 203, 204, 205, 206, 209, 211, 213, 214, 215, 216, 218, 223, 224, 225, 227, 228, 230, 232, 234]
def split : Second.Split 12 := ⟨7,2,9,2,8,3,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-13,13),.west⟩
def schedule := 0xd00000100000100000100000000100000000000100200300400000100000000000000100000100000100200000000000000000100200300400000000100000100000100200000100200000000100200300000100200300400000100200000100000100200300000100000100200300000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100000100000100000100200000000100200000000100200300000000100200300000000100000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 236 schedule :=
  Lift.checked (k:=235) (rs:=[12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 90, 91, 95, 96, 99, 100, 103, 105, 107, 109, 123, 136, 149, 161, 165, 167, 171, 173, 176, 181, 185, 186, 189, 192, 194, 196, 197, 202, 203, 204, 205, 206, 209, 211, 213, 214, 215, 216, 218, 223, 224, 225, 227, 228, 230, 232, 234]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=235) (rs:=[12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 90, 91, 95, 96, 99, 100, 103, 105, 107, 109, 123, 136, 149, 161, 165, 167, 171, 173, 176, 181, 185, 186, 189, 192, 194, 196, 197, 202, 203, 204, 205, 206, 209, 211, 213, 214, 215, 216, 218, 223, 224, 225, 227, 228, 230, 232, 234]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 236 schedule 11315 (start 21) gridRef14x393 := runRef14x393

theorem grid : Lift.gate 236 20 21 frame split 101370
    (Carrier.stop 236 schedule gridRef14x393) = true := by decide +kernel

theorem entered : Lift.Entry rule 101370 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-17,-32,43,54⟩ 235 21 101370
    (Carrier.stop 236 schedule gridRef14x393) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 101370 ≤ 235 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 101370 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 234 [12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 90, 91, 95, 96, 99, 100, 103, 105, 107, 109, 123, 136, 149, 161, 165, 167, 171, 173, 176, 181, 185, 186, 189, 192, 194, 196, 197, 202, 203, 204, 205, 206, 209, 211, 213, 214, 215, 216, 218, 223, 224, 225, 227, 228, 230, 232, 234]

theorem transferred : RawEntry witness split 101370 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 101370 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 101370 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=101370) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (101370+i)) 1052 (-2,2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=101370) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 235 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 101370 frame ∧
      Highway (fun i => orbit v (101370+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=235) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref14x393
