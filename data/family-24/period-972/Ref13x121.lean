import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x121 199 0xc00d00e00f01000000100000100000100200300400500000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00e00f01001100000000100000100200300400500600700800000100000100000100200300400500000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 29 "" 16384 7280
#last_grid gridRef13x121 runRef13x121

namespace Ref13x121
def rule := Lift.literal 198 [11, 24, 37, 50, 63, 76, 77, 83, 85, 87, 96, 98, 99, 117, 130, 143, 156, 169, 182, 183, 189, 191, 193]
def split : Second.Split 11 := ⟨1,0,1,7,9,10,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-24,24),.west⟩
def schedule := 0xc00d00e00f01000000100000100000100200300400500000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00e00f01001100000000100000100200300400500600700800000100000100000100200300400500000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 199 schedule :=
  Lift.checked (k:=198) (rs:=[11, 24, 37, 50, 63, 76, 77, 83, 85, 87, 96, 98, 99, 117, 130, 143, 156, 169, 182, 183, 189, 191, 193]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=198) (rs:=[11, 24, 37, 50, 63, 76, 77, 83, 85, 87, 96, 98, 99, 117, 130, 143, 156, 169, 182, 183, 189, 191, 193]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 199 schedule 7280 (start 29) gridRef13x121 := runRef13x121

theorem grid : Lift.gate 199 17 29 frame split 83188
    (Carrier.stop 199 schedule gridRef13x121) = true := by decide +kernel

theorem entered : Lift.Entry rule 83188 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-25,-19,43,49⟩ 198 29 83188
    (Carrier.stop 199 schedule gridRef13x121) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 83188 ≤ 198 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 83188 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 105 [11, 24, 37, 50, 63, 76, 77, 83, 85, 87, 96, 98, 99]

theorem transferred : RawEntry witness split 83188 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 83188 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 83188 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=83188) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (83188+i)) 972 (-2,2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=83188) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 198 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 83188 frame ∧
      Highway (fun i => orbit v (83188+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=198) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x121
