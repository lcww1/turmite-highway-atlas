import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x024 205 0xc00d00000100000000000100000100200000100000000000000000000000100200000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00000000000100000000100200300000100000000000100000100200000100000000000000000000000100200000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 17 "" 16384 5928
#last_grid gridRef13x024 runRef13x024

namespace Ref13x024
def rule := Lift.literal 204 [11, 24, 37, 50, 63, 75, 76, 79, 80, 81, 82, 83, 84, 85, 87, 90, 92, 93, 94, 96, 100, 101, 103, 104, 105, 117, 130, 143, 156, 169, 181, 182, 185, 186, 187, 188, 189, 190, 191, 193, 196, 198, 199, 200, 202]
def split : Second.Split 11 := ⟨0,2,0,8,7,11,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-4,20),.west⟩
def schedule := 0xc00d00000100000000000100000100200000100000000000000000000000100200000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00000000000100000000100200300000100000000000100000100200000100000000000000000000000100200000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 205 schedule :=
  Lift.checked (k:=204) (rs:=[11, 24, 37, 50, 63, 75, 76, 79, 80, 81, 82, 83, 84, 85, 87, 90, 92, 93, 94, 96, 100, 101, 103, 104, 105, 117, 130, 143, 156, 169, 181, 182, 185, 186, 187, 188, 189, 190, 191, 193, 196, 198, 199, 200, 202]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=204) (rs:=[11, 24, 37, 50, 63, 75, 76, 79, 80, 81, 82, 83, 84, 85, 87, 90, 92, 93, 94, 96, 100, 101, 103, 104, 105, 117, 130, 143, 156, 169, 181, 182, 185, 186, 187, 188, 189, 190, 191, 193, 196, 198, 199, 200, 202]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 205 schedule 5928 (start 17) gridRef13x024 := runRef13x024

theorem grid : Lift.gate 205 15 17 frame split 47344
    (Carrier.stop 205 schedule gridRef13x024) = true := by decide +kernel

theorem entered : Lift.Entry rule 47344 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-13,-18,32,42⟩ 204 17 47344
    (Carrier.stop 205 schedule gridRef13x024) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 47344 ≤ 204 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 47344 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 105 [11, 24, 37, 50, 63, 75, 76, 79, 80, 81, 82, 83, 84, 85, 87, 90, 92, 93, 94, 96, 100, 101, 103, 104, 105]

theorem transferred : RawEntry witness split 47344 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 47344 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 47344 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=47344) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (47344+i)) 972 (-2,2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=47344) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 204 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 47344 frame ∧
      Highway (fun i => orbit v (47344+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=204) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x024
