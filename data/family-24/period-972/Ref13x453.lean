import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x453 165 0xc00d00e00000000100200000100200000100200300000000100200300400000000100200300000100000100200000000000100200300000000000100200300400500600700800000100200300400500600700800900a00b00000100200000000000000100000100200300400500600700000100200300400000000000100000100200000000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 22 "" 16384 3907
#last_grid gridRef13x453 runRef13x453

namespace Ref13x453
def rule := Lift.literal 164 [11, 24, 37, 50, 63, 75, 76, 77, 80, 82, 83, 84, 89, 97, 99, 100, 101, 102, 105, 117, 126, 127, 128, 132, 133, 134, 137, 139, 143, 144, 149, 150, 154, 157, 160, 161]
def split : Second.Split 11 := ⟨5,2,2,3,7,9,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-2,-19),.south⟩
def schedule := 0xc00d00e00000000100200000100200000100200300000000100200300400000000100200300000100000100200000000000100200300000000000100200300400500600700800000100200300400500600700800900a00b00000100200000000000000100000100200300400500600700000100200300400000000000100000100200000000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 165 schedule :=
  Lift.checked (k:=164) (rs:=[11, 24, 37, 50, 63, 75, 76, 77, 80, 82, 83, 84, 89, 97, 99, 100, 101, 102, 105, 117, 126, 127, 128, 132, 133, 134, 137, 139, 143, 144, 149, 150, 154, 157, 160, 161]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=164) (rs:=[11, 24, 37, 50, 63, 75, 76, 77, 80, 82, 83, 84, 89, 97, 99, 100, 101, 102, 105, 117, 126, 127, 128, 132, 133, 134, 137, 139, 143, 144, 149, 150, 154, 157, 160, 161]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 165 schedule 3907 (start 22) gridRef13x453 := runRef13x453

theorem grid : Lift.gate 165 13 22 frame split 40091
    (Carrier.stop 165 schedule gridRef13x453) = true := by decide +kernel

theorem entered : Lift.Entry rule 40091 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-18,-20,41,34⟩ 164 22 40091
    (Carrier.stop 165 schedule gridRef13x453) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 40091 ≤ 164 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 40091 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 161 [11, 24, 37, 50, 63, 75, 76, 77, 80, 82, 83, 84, 89, 97, 99, 100, 101, 102, 105, 117, 126, 127, 128, 132, 133, 134, 137, 139, 143, 144, 149, 150, 154, 157, 160, 161]

theorem transferred : RawEntry witness split 40091 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 40091 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 40091 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=40091) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (40091+i)) 972 (-2,-2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=40091) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 164 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 40091 frame ∧
      Highway (fun i => orbit v (40091+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=164) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x453
