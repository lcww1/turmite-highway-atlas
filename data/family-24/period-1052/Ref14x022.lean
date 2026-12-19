import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef14x022 228 0xd00000100200300400000100200300000000000000000000000000100200000100200300000000100000100200300400500000100000000000100000100200300000000000000100200300400000100200000100000100200300000100000100200300000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100000100000100000100200000000100200000000100200300000000100200300000000100000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 19 "" 16384 13701
#last_grid gridRef14x022 runRef14x022

namespace Ref14x022
def rule := Lift.literal 227 [12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 90, 91, 95, 96, 99, 100, 103, 105, 107, 109, 123, 136, 149, 161, 165, 167, 171, 173, 176, 181, 182, 183, 184, 188, 190, 191, 192, 194, 200, 202, 203, 207, 210, 211, 212, 213, 214, 215, 216, 217, 221, 226]
def split : Second.Split 12 := ⟨0,1,9,9,9,3,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-13,13),.west⟩
def schedule := 0xd00000100200300400000100200300000000000000000000000000100200000100200300000000100000100200300400500000100000000000100000100200300000000000000100200300400000100200000100000100200300000100000100200300000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100000100000100000100200000000100200000000100200300000000100200300000000100000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 228 schedule :=
  Lift.checked (k:=227) (rs:=[12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 90, 91, 95, 96, 99, 100, 103, 105, 107, 109, 123, 136, 149, 161, 165, 167, 171, 173, 176, 181, 182, 183, 184, 188, 190, 191, 192, 194, 200, 202, 203, 207, 210, 211, 212, 213, 214, 215, 216, 217, 221, 226]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=227) (rs:=[12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 90, 91, 95, 96, 99, 100, 103, 105, 107, 109, 123, 136, 149, 161, 165, 167, 171, 173, 176, 181, 182, 183, 184, 188, 190, 191, 192, 194, 200, 202, 203, 207, 210, 211, 212, 213, 214, 215, 216, 217, 221, 226]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 228 schedule 13701 (start 19) gridRef14x022 := runRef14x022

theorem grid : Lift.gate 228 24 19 frame split 117702
    (Carrier.stop 228 schedule gridRef14x022) = true := by decide +kernel

theorem entered : Lift.Entry rule 117702 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-15,-25,48,51⟩ 227 19 117702
    (Carrier.stop 228 schedule gridRef14x022) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 117702 ≤ 227 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 117702 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 226 [12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 90, 91, 95, 96, 99, 100, 103, 105, 107, 109, 123, 136, 149, 161, 165, 167, 171, 173, 176, 181, 182, 183, 184, 188, 190, 191, 192, 194, 200, 202, 203, 207, 210, 211, 212, 213, 214, 215, 216, 217, 221, 226]

theorem transferred : RawEntry witness split 117702 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 117702 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 117702 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=117702) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (117702+i)) 1052 (-2,2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=117702) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 227 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 117702 frame ∧
      Highway (fun i => orbit v (117702+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=227) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref14x022
