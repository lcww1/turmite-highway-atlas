import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x297 142 0xc00d00e00f00000000100200300000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00e00000000000100200300000000100200300400000100000100000000100200300400000100200300000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 28 "" 16384 4531
#last_grid gridRef13x297 runRef13x297

namespace Ref13x297
def rule := Lift.literal 141 [11, 24, 37, 50, 63, 75, 76, 80, 85, 86, 88, 90, 95, 96, 100, 101, 102, 117, 130, 131, 132, 136, 137]
def split : Second.Split 11 := ⟨2,4,9,6,5,2,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-23,-5),.west⟩
def schedule := 0xc00d00e00f00000000100200300000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00e00000000000100200300000000100200300400000100000100000000100200300400000100200300000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 142 schedule :=
  Lift.checked (k:=141) (rs:=[11, 24, 37, 50, 63, 75, 76, 80, 85, 86, 88, 90, 95, 96, 100, 101, 102, 117, 130, 131, 132, 136, 137]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=141) (rs:=[11, 24, 37, 50, 63, 75, 76, 80, 85, 86, 88, 90, 95, 96, 100, 101, 102, 117, 130, 131, 132, 136, 137]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 142 schedule 4531 (start 28) gridRef13x297 := runRef13x297

theorem grid : Lift.gate 142 34 28 frame split 48118
    (Carrier.stop 142 schedule gridRef13x297) = true := by decide +kernel

theorem entered : Lift.Entry rule 48118 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-24,-20,40,38⟩ 141 28 48118
    (Carrier.stop 142 schedule gridRef13x297) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 48118 ≤ 141 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 48118 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 137 [11, 24, 37, 50, 63, 75, 76, 80, 85, 86, 88, 90, 95, 96, 100, 101, 102, 117, 130, 131, 132, 136, 137]

theorem transferred : RawEntry witness split 48118 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 48118 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 48118 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=48118) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (48118+i)) 972 (-2,2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=48118) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 141 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 48118 frame ∧
      Highway (fun i => orbit v (48118+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=141) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x297
