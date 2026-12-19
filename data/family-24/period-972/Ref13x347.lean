import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x347 161 0xc00d00e00f00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000000100000000100200000000000100000000100200000100200300400500600700000000100200000000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 11 "" 16384 1391
#last_grid gridRef13x347 runRef13x347

namespace Ref13x347
def rule := Lift.literal 160 [11, 24, 37, 50, 63, 75, 76, 77, 80, 81, 89, 92, 93, 95, 96, 97, 100, 101, 103, 104, 117, 130, 143, 156]
def split : Second.Split 11 := ⟨2,8,11,6,1,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(0,-17),.south⟩
def schedule := 0xc00d00e00f00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000000100000000100200000000000100000000100200000100200300400500600700000000100200000000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 161 schedule :=
  Lift.checked (k:=160) (rs:=[11, 24, 37, 50, 63, 75, 76, 77, 80, 81, 89, 92, 93, 95, 96, 97, 100, 101, 103, 104, 117, 130, 143, 156]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=160) (rs:=[11, 24, 37, 50, 63, 75, 76, 77, 80, 81, 89, 92, 93, 95, 96, 97, 100, 101, 103, 104, 117, 130, 143, 156]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 161 schedule 1391 (start 11) gridRef13x347 := runRef13x347

theorem grid : Lift.gate 161 13 11 frame split 15523
    (Carrier.stop 161 schedule gridRef13x347) = true := by decide +kernel

theorem entered : Lift.Entry rule 15523 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-7,-18,23,24⟩ 160 11 15523
    (Carrier.stop 161 schedule gridRef13x347) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 15523 ≤ 160 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 15523 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 105 [11, 24, 37, 50, 63, 75, 76, 77, 80, 81, 89, 92, 93, 95, 96, 97, 100, 101, 103, 104]

theorem transferred : RawEntry witness split 15523 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 15523 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 15523 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=15523) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (15523+i)) 972 (-2,-2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=15523) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 160 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 15523 frame ∧
      Highway (fun i => orbit v (15523+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=160) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x347
