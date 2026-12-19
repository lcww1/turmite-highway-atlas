import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x440 188 0xc00d00e00f01000000000000100200300400500600700800900a00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00000000100200000100200000100200300400500000000100000100200000100000000000000100200300000000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 34 "" 16384 8320
#last_grid gridRef13x440 runRef13x440

namespace Ref13x440
def rule := Lift.literal 187 [11, 24, 37, 50, 63, 75, 76, 77, 81, 82, 83, 84, 86, 89, 91, 92, 98, 101, 104, 105, 117, 130, 143, 156, 169, 180, 181, 182]
def split : Second.Split 11 := ⟨5,3,3,3,6,8,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-27,-6),.south⟩
def schedule := 0xc00d00e00f01000000000000100200300400500600700800900a00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00000000100200000100200000100200300400500000000100000100200000100000000000000100200300000000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 188 schedule :=
  Lift.checked (k:=187) (rs:=[11, 24, 37, 50, 63, 75, 76, 77, 81, 82, 83, 84, 86, 89, 91, 92, 98, 101, 104, 105, 117, 130, 143, 156, 169, 180, 181, 182]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=187) (rs:=[11, 24, 37, 50, 63, 75, 76, 77, 81, 82, 83, 84, 86, 89, 91, 92, 98, 101, 104, 105, 117, 130, 143, 156, 169, 180, 181, 182]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 188 schedule 8320 (start 34) gridRef13x440 := runRef13x440

theorem grid : Lift.gate 188 21 34 frame split 74633
    (Carrier.stop 188 schedule gridRef13x440) = true := by decide +kernel

theorem entered : Lift.Entry rule 74633 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-30,-15,57,36⟩ 187 34 74633
    (Carrier.stop 188 schedule gridRef13x440) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 74633 ≤ 187 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 74633 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 182 [11, 24, 37, 50, 63, 75, 76, 77, 81, 82, 83, 84, 86, 89, 91, 92, 98, 101, 104, 105, 117, 130, 143, 156, 169, 180, 181, 182]

theorem transferred : RawEntry witness split 74633 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 74633 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 74633 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=74633) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (74633+i)) 972 (-2,-2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=74633) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 187 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 74633 frame ∧
      Highway (fun i => orbit v (74633+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=187) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x440
