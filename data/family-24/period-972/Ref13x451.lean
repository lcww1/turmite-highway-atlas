import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x451 263 0xc00d00e00000000100000000100000000100200300000100000000000100200000100000000000100200000000100200000000000100000100000100200300000100200300000000100200300400500000100200000000000100000000000000000100200000000000100000100200300400500600700000100200300000100200300400500600700800900000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00000000000100200300400500600700000100000100000100000100000100000000100000100200000000100000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 21 "" 16384 15713
#last_grid gridRef13x451 runRef13x451

namespace Ref13x451
def rule := Lift.literal 262 [11, 24, 37, 50, 63, 75, 76, 78, 79, 82, 84, 85, 87, 89, 91, 93, 95, 103, 104, 105, 117, 130, 143, 156, 169, 179, 183, 191, 193, 194, 195, 198, 199, 200, 201, 202, 204, 205, 206, 209, 215, 216, 220, 224, 226, 228, 229, 230, 233, 234, 237, 238, 239, 241, 244, 245, 246, 248, 252, 253, 255, 256, 258, 259]
def split : Second.Split 11 := ⟨3,7,7,5,2,4,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-13,21),.west⟩
def schedule := 0xc00d00e00000000100000000100000000100200300000100000000000100200000100000000000100200000000100200000000000100000100000100200300000100200300000000100200300400500000100200000000000100000000000000000100200000000000100000100200300400500600700000100200300000100200300400500600700800900000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00000000000100200300400500600700000100000100000100000100000100000000100000100200000000100000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 263 schedule :=
  Lift.checked (k:=262) (rs:=[11, 24, 37, 50, 63, 75, 76, 78, 79, 82, 84, 85, 87, 89, 91, 93, 95, 103, 104, 105, 117, 130, 143, 156, 169, 179, 183, 191, 193, 194, 195, 198, 199, 200, 201, 202, 204, 205, 206, 209, 215, 216, 220, 224, 226, 228, 229, 230, 233, 234, 237, 238, 239, 241, 244, 245, 246, 248, 252, 253, 255, 256, 258, 259]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=262) (rs:=[11, 24, 37, 50, 63, 75, 76, 78, 79, 82, 84, 85, 87, 89, 91, 93, 95, 103, 104, 105, 117, 130, 143, 156, 169, 179, 183, 191, 193, 194, 195, 198, 199, 200, 201, 202, 204, 205, 206, 209, 215, 216, 220, 224, 226, 228, 229, 230, 233, 234, 237, 238, 239, 241, 244, 245, 246, 248, 252, 253, 255, 256, 258, 259]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 263 schedule 15713 (start 21) gridRef13x451 := runRef13x451

theorem grid : Lift.gate 263 17 21 frame split 121062
    (Carrier.stop 263 schedule gridRef13x451) = true := by decide +kernel

theorem entered : Lift.Entry rule 121062 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-17,-23,47,50⟩ 262 21 121062
    (Carrier.stop 263 schedule gridRef13x451) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 121062 ≤ 262 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 121062 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 259 [11, 24, 37, 50, 63, 75, 76, 78, 79, 82, 84, 85, 87, 89, 91, 93, 95, 103, 104, 105, 117, 130, 143, 156, 169, 179, 183, 191, 193, 194, 195, 198, 199, 200, 201, 202, 204, 205, 206, 209, 215, 216, 220, 224, 226, 228, 229, 230, 233, 234, 237, 238, 239, 241, 244, 245, 246, 248, 252, 253, 255, 256, 258, 259]

theorem transferred : RawEntry witness split 121062 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 121062 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 121062 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=121062) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (121062+i)) 972 (-2,2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=121062) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 262 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 121062 frame ∧
      Highway (fun i => orbit v (121062+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=262) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x451
