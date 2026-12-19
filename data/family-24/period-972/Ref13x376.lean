import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x376 261 0xc00d00000100200300400000000100200000100200300000100000100000100000000100200000100200300400000000100000000000100000100200300400500000000000000000100200000100200300000000000100000000000000000100200000000000100000100200300400500600700000100200300000100200300400500600700800900000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00000000000100200300400500600700000100000100000100000100000100000000100000100200000000100000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 28 "" 16384 22731
#last_grid gridRef13x376 runRef13x376

namespace Ref13x376
def rule := Lift.literal 260 [11, 24, 37, 50, 63, 75, 76, 78, 79, 82, 84, 85, 87, 89, 91, 93, 95, 103, 104, 105, 117, 130, 143, 156, 169, 179, 183, 191, 193, 194, 195, 198, 199, 200, 201, 202, 204, 205, 206, 210, 213, 214, 215, 216, 217, 223, 225, 226, 227, 229, 230, 235, 238, 239, 241, 243, 245, 249, 252, 253, 258]
def split : Second.Split 11 := ⟨5,8,7,3,1,4,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-13,21),.west⟩
def schedule := 0xc00d00000100200300400000000100200000100200300000100000100000100000000100200000100200300400000000100000000000100000100200300400500000000000000000100200000100200300000000000100000000000000000100200000000000100000100200300400500600700000100200300000100200300400500600700800900000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00000000000100200300400500600700000100000100000100000100000100000000100000100200000000100000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 261 schedule :=
  Lift.checked (k:=260) (rs:=[11, 24, 37, 50, 63, 75, 76, 78, 79, 82, 84, 85, 87, 89, 91, 93, 95, 103, 104, 105, 117, 130, 143, 156, 169, 179, 183, 191, 193, 194, 195, 198, 199, 200, 201, 202, 204, 205, 206, 210, 213, 214, 215, 216, 217, 223, 225, 226, 227, 229, 230, 235, 238, 239, 241, 243, 245, 249, 252, 253, 258]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=260) (rs:=[11, 24, 37, 50, 63, 75, 76, 78, 79, 82, 84, 85, 87, 89, 91, 93, 95, 103, 104, 105, 117, 130, 143, 156, 169, 179, 183, 191, 193, 194, 195, 198, 199, 200, 201, 202, 204, 205, 206, 210, 213, 214, 215, 216, 217, 223, 225, 226, 227, 229, 230, 235, 238, 239, 241, 243, 245, 249, 252, 253, 258]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 261 schedule 22731 (start 28) gridRef13x376 := runRef13x376

theorem grid : Lift.gate 261 18 28 frame split 172378
    (Carrier.stop 261 schedule gridRef13x376) = true := by decide +kernel

theorem entered : Lift.Entry rule 172378 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-24,-23,65,51⟩ 260 28 172378
    (Carrier.stop 261 schedule gridRef13x376) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 172378 ≤ 260 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 172378 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 258 [11, 24, 37, 50, 63, 75, 76, 78, 79, 82, 84, 85, 87, 89, 91, 93, 95, 103, 104, 105, 117, 130, 143, 156, 169, 179, 183, 191, 193, 194, 195, 198, 199, 200, 201, 202, 204, 205, 206, 210, 213, 214, 215, 216, 217, 223, 225, 226, 227, 229, 230, 235, 238, 239, 241, 243, 245, 249, 252, 253, 258]

theorem transferred : RawEntry witness split 172378 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 172378 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 172378 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=172378) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (172378+i)) 972 (-2,2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=172378) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 260 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 172378 frame ∧
      Highway (fun i => orbit v (172378+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=260) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x376
