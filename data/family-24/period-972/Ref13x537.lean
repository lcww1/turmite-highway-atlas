import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x537 218 0xc00d00e00f01001101200000000100200300000000000100000100000100200300400500600000000100000100000100200300400000100000100000100000100200300000000100000100200300400000000000000100000100000000100200000000000000000100200000100200300400500600700800000000100200300000100200300000100200000100200000100000100200000100200300400500600700800900a00b00000100000100000000100200000000100000000000100200300000100200300000000000100000100200300000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 29 "" 16384 14127
#last_grid gridRef13x537 runRef13x537

namespace Ref13x537
def rule := Lift.literal 217 [11, 24, 37, 50, 63, 75, 76, 80, 82, 83, 84, 88, 92, 93, 94, 96, 97, 100, 101, 103, 105, 117, 120, 122, 125, 128, 132, 136, 137, 146, 149, 150, 151, 152, 153, 156, 157, 159, 161, 162, 163, 164, 169, 171, 172, 176, 178, 180, 182, 187, 189, 191, 192, 199, 201, 203, 204, 205, 209, 210]
def split : Second.Split 11 := ⟨4,5,2,4,4,9,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-10,-15),.south⟩
def schedule := 0xc00d00e00f01001101200000000100200300000000000100000100000100200300400500600000000100000100000100200300400000100000100000100000100200300000000100000100200300400000000000000100000100000000100200000000000000000100200000100200300400500600700800000000100200300000100200300000100200000100200000100000100200000100200300400500600700800900a00b00000100000100000000100200000000100000000000100200300000100200300000000000100000100200300000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 218 schedule :=
  Lift.checked (k:=217) (rs:=[11, 24, 37, 50, 63, 75, 76, 80, 82, 83, 84, 88, 92, 93, 94, 96, 97, 100, 101, 103, 105, 117, 120, 122, 125, 128, 132, 136, 137, 146, 149, 150, 151, 152, 153, 156, 157, 159, 161, 162, 163, 164, 169, 171, 172, 176, 178, 180, 182, 187, 189, 191, 192, 199, 201, 203, 204, 205, 209, 210]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=217) (rs:=[11, 24, 37, 50, 63, 75, 76, 80, 82, 83, 84, 88, 92, 93, 94, 96, 97, 100, 101, 103, 105, 117, 120, 122, 125, 128, 132, 136, 137, 146, 149, 150, 151, 152, 153, 156, 157, 159, 161, 162, 163, 164, 169, 171, 172, 176, 178, 180, 182, 187, 189, 191, 192, 199, 201, 203, 204, 205, 209, 210]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 218 schedule 14127 (start 29) gridRef13x537 := runRef13x537

theorem grid : Lift.gate 218 15 29 frame split 100635
    (Carrier.stop 218 schedule gridRef13x537) = true := by decide +kernel

theorem entered : Lift.Entry rule 100635 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-25,-18,45,47⟩ 217 29 100635
    (Carrier.stop 218 schedule gridRef13x537) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 100635 ≤ 217 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 100635 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 210 [11, 24, 37, 50, 63, 75, 76, 80, 82, 83, 84, 88, 92, 93, 94, 96, 97, 100, 101, 103, 105, 117, 120, 122, 125, 128, 132, 136, 137, 146, 149, 150, 151, 152, 153, 156, 157, 159, 161, 162, 163, 164, 169, 171, 172, 176, 178, 180, 182, 187, 189, 191, 192, 199, 201, 203, 204, 205, 209, 210]

theorem transferred : RawEntry witness split 100635 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 100635 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 100635 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=100635) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (100635+i)) 972 (-2,-2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=100635) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 217 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 100635 frame ∧
      Highway (fun i => orbit v (100635+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=217) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x537
