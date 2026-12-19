import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x359 149 0xc00d00e00f01000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00000100200000000000000000000100200000100200000100200000000100000000000100000100000100000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 23 "" 16384 5210
#last_grid gridRef13x359 runRef13x359

namespace Ref13x359
def rule := Lift.literal 148 [11, 24, 37, 50, 63, 76, 77, 79, 81, 83, 84, 85, 87, 88, 91, 94, 97, 98, 99, 100, 101, 102, 105, 117, 130, 143]
def split : Second.Split 11 := ⟨2,9,11,6,0,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(15,-13),.east⟩
def schedule := 0xc00d00e00f01000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00000100200000000000000000000100200000100200000100200000000100000000000100000100000100000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 149 schedule :=
  Lift.checked (k:=148) (rs:=[11, 24, 37, 50, 63, 76, 77, 79, 81, 83, 84, 85, 87, 88, 91, 94, 97, 98, 99, 100, 101, 102, 105, 117, 130, 143]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=148) (rs:=[11, 24, 37, 50, 63, 76, 77, 79, 81, 83, 84, 85, 87, 88, 91, 94, 97, 98, 99, 100, 101, 102, 105, 117, 130, 143]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 149 schedule 5210 (start 23) gridRef13x359 := runRef13x359

theorem grid : Lift.gate 149 14 23 frame split 51002
    (Carrier.stop 149 schedule gridRef13x359) = true := by decide +kernel

theorem entered : Lift.Entry rule 51002 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-19,-15,41,38⟩ 148 23 51002
    (Carrier.stop 149 schedule gridRef13x359) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 51002 ≤ 148 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 51002 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 105 [11, 24, 37, 50, 63, 76, 77, 79, 81, 83, 84, 85, 87, 88, 91, 94, 97, 98, 99, 100, 101, 102, 105]

theorem transferred : RawEntry witness split 51002 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 51002 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 51002 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=51002) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (51002+i)) 972 (2,-2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=51002) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 148 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 51002 frame ∧
      Highway (fun i => orbit v (51002+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=148) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x359
