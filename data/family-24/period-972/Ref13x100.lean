import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x100 251 0xc00d00e00f01001101201301401500000000000000100000100000100000100000100200000000100200300000000000100000000000100200300400500000100200000000000100000000000000000100200000000000100000100200300400500600700000100200300000100200300400500600700800900000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00000000000100200300400500600700000100000100000100000100000100000000100000100200000000100000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 22 "" 16384 12844
#last_grid gridRef13x100 runRef13x100

namespace Ref13x100
def rule := Lift.literal 250 [11, 24, 37, 50, 63, 75, 76, 78, 79, 82, 84, 85, 87, 89, 91, 93, 95, 103, 104, 105, 117, 130, 143, 156, 169, 179, 183, 191, 193, 194, 195, 198, 199, 200, 201, 202, 204, 205, 206, 209, 215, 216, 217, 219, 220, 221, 225, 226, 229, 231, 233, 235, 237, 238, 239, 240]
def split : Second.Split 11 := ⟨0,8,4,8,1,7,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-14,22),.west⟩
def schedule := 0xc00d00e00f01001101201301401500000000000000100000100000100000100000100200000000100200300000000000100000000000100200300400500000100200000000000100000000000000000100200000000000100000100200300400500600700000100200300000100200300400500600700800900000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00000000000100200300400500600700000100000100000100000100000100000000100000100200000000100000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 251 schedule :=
  Lift.checked (k:=250) (rs:=[11, 24, 37, 50, 63, 75, 76, 78, 79, 82, 84, 85, 87, 89, 91, 93, 95, 103, 104, 105, 117, 130, 143, 156, 169, 179, 183, 191, 193, 194, 195, 198, 199, 200, 201, 202, 204, 205, 206, 209, 215, 216, 217, 219, 220, 221, 225, 226, 229, 231, 233, 235, 237, 238, 239, 240]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=250) (rs:=[11, 24, 37, 50, 63, 75, 76, 78, 79, 82, 84, 85, 87, 89, 91, 93, 95, 103, 104, 105, 117, 130, 143, 156, 169, 179, 183, 191, 193, 194, 195, 198, 199, 200, 201, 202, 204, 205, 206, 209, 215, 216, 217, 219, 220, 221, 225, 226, 229, 231, 233, 235, 237, 238, 239, 240]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 251 schedule 12844 (start 22) gridRef13x100 := runRef13x100

theorem grid : Lift.gate 251 15 22 frame split 101464
    (Carrier.stop 251 schedule gridRef13x100) = true := by decide +kernel

theorem entered : Lift.Entry rule 101464 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-18,-20,47,46⟩ 250 22 101464
    (Carrier.stop 251 schedule gridRef13x100) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 101464 ≤ 250 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 101464 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 240 [11, 24, 37, 50, 63, 75, 76, 78, 79, 82, 84, 85, 87, 89, 91, 93, 95, 103, 104, 105, 117, 130, 143, 156, 169, 179, 183, 191, 193, 194, 195, 198, 199, 200, 201, 202, 204, 205, 206, 209, 215, 216, 217, 219, 220, 221, 225, 226, 229, 231, 233, 235, 237, 238, 239, 240]

theorem transferred : RawEntry witness split 101464 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 101464 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 101464 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=101464) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (101464+i)) 972 (-2,2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=101464) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 250 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 101464 frame ∧
      Highway (fun i => orbit v (101464+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=250) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x100
