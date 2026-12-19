import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x265 168 0xc00d00000000000100000000100200300000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00000000100000000100000000000100200300400000100200000100200300000100000100000000100200000000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 12 "" 16384 2046
#last_grid gridRef13x265 runRef13x265

namespace Ref13x265
def rule := Lift.literal 167 [11, 24, 37, 50, 63, 75, 76, 77, 80, 81, 83, 85, 89, 92, 97, 98, 99, 101, 102, 104, 105, 117, 130, 143, 156, 160, 161, 163, 164, 165]
def split : Second.Split 11 := ⟨6,7,10,2,2,1,rfl,rfl,rfl⟩
def frame : Frame := ⟨(21,-5),.east⟩
def schedule := 0xc00d00000000000100000000100200300000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00000000100000000100000000000100200300400000100200000100200300000100000100000000100200000000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 168 schedule :=
  Lift.checked (k:=167) (rs:=[11, 24, 37, 50, 63, 75, 76, 77, 80, 81, 83, 85, 89, 92, 97, 98, 99, 101, 102, 104, 105, 117, 130, 143, 156, 160, 161, 163, 164, 165]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=167) (rs:=[11, 24, 37, 50, 63, 75, 76, 77, 80, 81, 83, 85, 89, 92, 97, 98, 99, 101, 102, 104, 105, 117, 130, 143, 156, 160, 161, 163, 164, 165]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 168 schedule 2046 (start 12) gridRef13x265 := runRef13x265

theorem grid : Lift.gate 168 20 12 frame split 22530
    (Carrier.stop 168 schedule gridRef13x265) = true := by decide +kernel

theorem entered : Lift.Entry rule 22530 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-8,-13,31,26⟩ 167 12 22530
    (Carrier.stop 168 schedule gridRef13x265) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 22530 ≤ 167 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 22530 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 165 [11, 24, 37, 50, 63, 75, 76, 77, 80, 81, 83, 85, 89, 92, 97, 98, 99, 101, 102, 104, 105, 117, 130, 143, 156, 160, 161, 163, 164, 165]

theorem transferred : RawEntry witness split 22530 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 22530 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 22530 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=22530) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (22530+i)) 972 (2,-2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=22530) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 167 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 22530 frame ∧
      Highway (fun i => orbit v (22530+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=167) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x265
