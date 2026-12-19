import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x287 175 0xc00d00e00f01000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00000000000100000100200300000000100200300000000100200300400000000100200300400000100000000000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 18 "" 16384 2657
#last_grid gridRef13x287 runRef13x287

namespace Ref13x287
def rule := Lift.literal 174 [11, 24, 37, 50, 63, 75, 76, 77, 78, 80, 85, 86, 91, 92, 96, 97, 101, 103, 104, 105, 117, 130, 143, 156, 169]
def split : Second.Split 11 := ⟨2,3,11,6,6,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(13,2),.north⟩
def schedule := 0xc00d00e00f01000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00000000000100000100200300000000100200300000000100200300400000000100200300400000100000000000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 175 schedule :=
  Lift.checked (k:=174) (rs:=[11, 24, 37, 50, 63, 75, 76, 77, 78, 80, 85, 86, 91, 92, 96, 97, 101, 103, 104, 105, 117, 130, 143, 156, 169]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=174) (rs:=[11, 24, 37, 50, 63, 75, 76, 77, 78, 80, 85, 86, 91, 92, 96, 97, 101, 103, 104, 105, 117, 130, 143, 156, 169]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 175 schedule 2657 (start 18) gridRef13x287 := runRef13x287

theorem grid : Lift.gate 175 21 18 frame split 28297
    (Carrier.stop 175 schedule gridRef13x287) = true := by decide +kernel

theorem entered : Lift.Entry rule 28297 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-14,-21,34,33⟩ 174 18 28297
    (Carrier.stop 175 schedule gridRef13x287) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 28297 ≤ 174 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 28297 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 105 [11, 24, 37, 50, 63, 75, 76, 77, 78, 80, 85, 86, 91, 92, 96, 97, 101, 103, 104, 105]

theorem transferred : RawEntry witness split 28297 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 28297 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 28297 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=28297) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (28297+i)) 972 (2,2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=28297) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 174 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 28297 frame ∧
      Highway (fun i => orbit v (28297+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=174) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x287
