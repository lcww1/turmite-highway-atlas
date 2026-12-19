import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x463 245 0xc00000000000000000000000100000000100200300400000100000100000100000100000000000100200300000100000100000100000000100000000000100000000000000000100200000000000100000100200300400500600700000100200300000100200300400500600700800900000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00000000000100200300400500600700000100000100000100000100000100000000100000100200000000100000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 20 "" 16384 13035
#last_grid gridRef13x463 runRef13x463

namespace Ref13x463
def rule := Lift.literal 244 [11, 24, 37, 50, 63, 75, 76, 78, 79, 82, 84, 85, 87, 89, 91, 93, 95, 103, 104, 105, 117, 130, 143, 156, 169, 179, 183, 191, 193, 194, 195, 198, 199, 200, 201, 202, 204, 205, 206, 208, 209, 211, 213, 215, 219, 220, 221, 223, 225, 227, 229, 234, 235, 237, 238, 239, 240, 241, 242, 243]
def split : Second.Split 11 := ⟨3,8,7,5,1,4,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-13,21),.west⟩
def schedule := 0xc00000000000000000000000100000000100200300400000100000100000100000100000000000100200300000100000100000100000000100000000000100000000000000000100200000000000100000100200300400500600700000100200300000100200300400500600700800900000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00000000000100200300400500600700000100000100000100000100000100000000100000100200000000100000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 245 schedule :=
  Lift.checked (k:=244) (rs:=[11, 24, 37, 50, 63, 75, 76, 78, 79, 82, 84, 85, 87, 89, 91, 93, 95, 103, 104, 105, 117, 130, 143, 156, 169, 179, 183, 191, 193, 194, 195, 198, 199, 200, 201, 202, 204, 205, 206, 208, 209, 211, 213, 215, 219, 220, 221, 223, 225, 227, 229, 234, 235, 237, 238, 239, 240, 241, 242, 243]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=244) (rs:=[11, 24, 37, 50, 63, 75, 76, 78, 79, 82, 84, 85, 87, 89, 91, 93, 95, 103, 104, 105, 117, 130, 143, 156, 169, 179, 183, 191, 193, 194, 195, 198, 199, 200, 201, 202, 204, 205, 206, 208, 209, 211, 213, 215, 219, 220, 221, 223, 225, 227, 229, 234, 235, 237, 238, 239, 240, 241, 242, 243]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 245 schedule 13035 (start 20) gridRef13x463 := runRef13x463

theorem grid : Lift.gate 245 15 20 frame split 105334
    (Carrier.stop 245 schedule gridRef13x463) = true := by decide +kernel

theorem entered : Lift.Entry rule 105334 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-16,-17,57,42⟩ 244 20 105334
    (Carrier.stop 245 schedule gridRef13x463) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 105334 ≤ 244 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 105334 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 243 [11, 24, 37, 50, 63, 75, 76, 78, 79, 82, 84, 85, 87, 89, 91, 93, 95, 103, 104, 105, 117, 130, 143, 156, 169, 179, 183, 191, 193, 194, 195, 198, 199, 200, 201, 202, 204, 205, 206, 208, 209, 211, 213, 215, 219, 220, 221, 223, 225, 227, 229, 234, 235, 237, 238, 239, 240, 241, 242, 243]

theorem transferred : RawEntry witness split 105334 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 105334 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 105334 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=105334) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (105334+i)) 972 (-2,2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=105334) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 244 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 105334 frame ∧
      Highway (fun i => orbit v (105334+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=244) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x463
