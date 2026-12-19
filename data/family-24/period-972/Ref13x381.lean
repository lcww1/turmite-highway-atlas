import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x381 201 0xc00000100200000100200300000000000100000000100000100000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00000100200000000000000000100200300000100000000000000000100000000000100000000100000100000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 40 "" 16384 11567
#last_grid gridRef13x381 runRef13x381

namespace Ref13x381
def rule := Lift.literal 200 [11, 24, 37, 50, 63, 76, 77, 79, 81, 82, 84, 85, 86, 88, 89, 90, 91, 92, 94, 98, 99, 100, 101, 102, 105, 117, 130, 143, 156, 169, 182, 183, 185, 187, 188, 190, 191, 192, 196, 199]
def split : Second.Split 11 := ⟨5,8,2,3,1,9,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-5,34),.north⟩
def schedule := 0xc00000100200000100200300000000000100000000100000100000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00000100200000000000000000100200300000100000000000000000100000000000100000000100000100000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 201 schedule :=
  Lift.checked (k:=200) (rs:=[11, 24, 37, 50, 63, 76, 77, 79, 81, 82, 84, 85, 86, 88, 89, 90, 91, 92, 94, 98, 99, 100, 101, 102, 105, 117, 130, 143, 156, 169, 182, 183, 185, 187, 188, 190, 191, 192, 196, 199]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=200) (rs:=[11, 24, 37, 50, 63, 76, 77, 79, 81, 82, 84, 85, 86, 88, 89, 90, 91, 92, 94, 98, 99, 100, 101, 102, 105, 117, 130, 143, 156, 169, 182, 183, 185, 187, 188, 190, 191, 192, 196, 199]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 201 schedule 11567 (start 40) gridRef13x381 := runRef13x381

theorem grid : Lift.gate 201 13 40 frame split 96981
    (Carrier.stop 201 schedule gridRef13x381) = true := by decide +kernel

theorem entered : Lift.Entry rule 96981 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-36,-14,58,50⟩ 200 40 96981
    (Carrier.stop 201 schedule gridRef13x381) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 96981 ≤ 200 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 96981 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 199 [11, 24, 37, 50, 63, 76, 77, 79, 81, 82, 84, 85, 86, 88, 89, 90, 91, 92, 94, 98, 99, 100, 101, 102, 105, 117, 130, 143, 156, 169, 182, 183, 185, 187, 188, 190, 191, 192, 196, 199]

theorem transferred : RawEntry witness split 96981 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 96981 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 96981 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=96981) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (96981+i)) 972 (2,2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=96981) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 200 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 96981 frame ∧
      Highway (fun i => orbit v (96981+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=200) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x381
