import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x415 252 0xc00d00e00000100000100000000000000100200300000100000000000100000000100000100000000100200300000000100200300000000100200300400500000100200000000000100000000000000000100200000000000100000100200300400500600700000100200300000100200300400500600700800900000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00000000000100200300400500600700000100000100000100000100000100000000100000100200000000100000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 19 "" 16384 11533
#last_grid gridRef13x415 runRef13x415

namespace Ref13x415
def rule := Lift.literal 251 [11, 24, 37, 50, 63, 75, 76, 78, 79, 82, 84, 85, 87, 89, 91, 93, 95, 103, 104, 105, 117, 130, 143, 156, 169, 179, 183, 191, 193, 194, 195, 198, 199, 200, 201, 202, 204, 205, 206, 209, 215, 216, 220, 221, 225, 226, 228, 230, 231, 233, 234, 235, 237, 241, 242, 243, 244, 246, 248]
def split : Second.Split 11 := ⟨3,4,7,5,5,4,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-13,21),.west⟩
def schedule := 0xc00d00e00000100000100000000000000100200300000100000000000100000000100000100000000100200300000000100200300000000100200300400500000100200000000000100000000000000000100200000000000100000100200300400500600700000100200300000100200300400500600700800900000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00000000000100200300400500600700000100000100000100000100000100000000100000100200000000100000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 252 schedule :=
  Lift.checked (k:=251) (rs:=[11, 24, 37, 50, 63, 75, 76, 78, 79, 82, 84, 85, 87, 89, 91, 93, 95, 103, 104, 105, 117, 130, 143, 156, 169, 179, 183, 191, 193, 194, 195, 198, 199, 200, 201, 202, 204, 205, 206, 209, 215, 216, 220, 221, 225, 226, 228, 230, 231, 233, 234, 235, 237, 241, 242, 243, 244, 246, 248]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=251) (rs:=[11, 24, 37, 50, 63, 75, 76, 78, 79, 82, 84, 85, 87, 89, 91, 93, 95, 103, 104, 105, 117, 130, 143, 156, 169, 179, 183, 191, 193, 194, 195, 198, 199, 200, 201, 202, 204, 205, 206, 209, 215, 216, 220, 221, 225, 226, 228, 230, 231, 233, 234, 235, 237, 241, 242, 243, 244, 246, 248]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 252 schedule 11533 (start 19) gridRef13x415 := runRef13x415

theorem grid : Lift.gate 252 15 19 frame split 90922
    (Carrier.stop 252 schedule gridRef13x415) = true := by decide +kernel

theorem entered : Lift.Entry rule 90922 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-15,-18,44,43⟩ 251 19 90922
    (Carrier.stop 252 schedule gridRef13x415) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 90922 ≤ 251 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 90922 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 248 [11, 24, 37, 50, 63, 75, 76, 78, 79, 82, 84, 85, 87, 89, 91, 93, 95, 103, 104, 105, 117, 130, 143, 156, 169, 179, 183, 191, 193, 194, 195, 198, 199, 200, 201, 202, 204, 205, 206, 209, 215, 216, 220, 221, 225, 226, 228, 230, 231, 233, 234, 235, 237, 241, 242, 243, 244, 246, 248]

theorem transferred : RawEntry witness split 90922 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 90922 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 90922 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=90922) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (90922+i)) 972 (-2,2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=90922) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 251 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 90922 frame ∧
      Highway (fun i => orbit v (90922+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=251) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x415
