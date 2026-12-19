import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x405 178 0xc00d00e00000000100000100000100200000100200300400000100000100200000000000000000000000100200300400000000100200000100000000000100200000000000100200300000000000100200300400500600700800000100200300400500600700800900a00b00000100200000000000000100000100200300400500600700000100200300400000000000100000100200000000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 11 "" 16384 4141
#last_grid gridRef13x405 runRef13x405

namespace Ref13x405
def rule := Lift.literal 177 [11, 24, 37, 50, 63, 75, 76, 77, 80, 82, 83, 84, 89, 97, 99, 100, 101, 102, 105, 117, 126, 127, 128, 132, 133, 134, 137, 138, 139, 141, 144, 145, 150, 151, 152, 153, 154, 155, 156, 159, 161, 166, 169, 171, 173, 174]
def split : Second.Split 11 := ⟨5,6,2,3,3,9,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-2,-19),.south⟩
def schedule := 0xc00d00e00000000100000100000100200000100200300400000100000100200000000000000000000000100200300400000000100200000100000000000100200000000000100200300000000000100200300400500600700800000100200300400500600700800900a00b00000100200000000000000100000100200300400500600700000100200300400000000000100000100200000000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 178 schedule :=
  Lift.checked (k:=177) (rs:=[11, 24, 37, 50, 63, 75, 76, 77, 80, 82, 83, 84, 89, 97, 99, 100, 101, 102, 105, 117, 126, 127, 128, 132, 133, 134, 137, 138, 139, 141, 144, 145, 150, 151, 152, 153, 154, 155, 156, 159, 161, 166, 169, 171, 173, 174]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=177) (rs:=[11, 24, 37, 50, 63, 75, 76, 77, 80, 82, 83, 84, 89, 97, 99, 100, 101, 102, 105, 117, 126, 127, 128, 132, 133, 134, 137, 138, 139, 141, 144, 145, 150, 151, 152, 153, 154, 155, 156, 159, 161, 166, 169, 171, 173, 174]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 178 schedule 4141 (start 11) gridRef13x405 := runRef13x405

theorem grid : Lift.gate 178 13 11 frame split 36611
    (Carrier.stop 178 schedule gridRef13x405) = true := by decide +kernel

theorem entered : Lift.Entry rule 36611 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-7,-20,30,34⟩ 177 11 36611
    (Carrier.stop 178 schedule gridRef13x405) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 36611 ≤ 177 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 36611 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 174 [11, 24, 37, 50, 63, 75, 76, 77, 80, 82, 83, 84, 89, 97, 99, 100, 101, 102, 105, 117, 126, 127, 128, 132, 133, 134, 137, 138, 139, 141, 144, 145, 150, 151, 152, 153, 154, 155, 156, 159, 161, 166, 169, 171, 173, 174]

theorem transferred : RawEntry witness split 36611 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 36611 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 36611 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=36611) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (36611+i)) 972 (-2,-2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=36611) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 177 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 36611 frame ∧
      Highway (fun i => orbit v (36611+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=177) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x405
