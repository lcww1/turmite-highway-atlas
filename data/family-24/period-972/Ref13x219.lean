import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x219 200 0xc00000100200300400000000100000000000100200000000100000000000000100000000100200300000000100000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00000100000000000000000000000000100000000000100200000100200300400500600700800000100000000100000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 28 "" 16384 13581
#last_grid gridRef13x219 runRef13x219

namespace Ref13x219
def rule := Lift.literal 199 [11, 24, 37, 50, 63, 75, 77, 78, 80, 89, 92, 93, 94, 96, 97, 98, 99, 100, 101, 102, 103, 105, 117, 130, 143, 156, 169, 171, 172, 176, 177, 179, 180, 181, 182, 184, 185, 188, 189, 190, 192, 193, 198]
def split : Second.Split 11 := ⟨7,1,8,1,8,3,rfl,rfl,rfl⟩
def frame : Frame := ⟨(12,-26),.east⟩
def schedule := 0xc00000100200300400000000100000000000100200000000100000000000000100000000100200300000000100000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00000100000000000000000000000000100000000000100200000100200300400500600700800000100000000100000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 200 schedule :=
  Lift.checked (k:=199) (rs:=[11, 24, 37, 50, 63, 75, 77, 78, 80, 89, 92, 93, 94, 96, 97, 98, 99, 100, 101, 102, 103, 105, 117, 130, 143, 156, 169, 171, 172, 176, 177, 179, 180, 181, 182, 184, 185, 188, 189, 190, 192, 193, 198]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=199) (rs:=[11, 24, 37, 50, 63, 75, 77, 78, 80, 89, 92, 93, 94, 96, 97, 98, 99, 100, 101, 102, 103, 105, 117, 130, 143, 156, 169, 171, 172, 176, 177, 179, 180, 181, 182, 184, 185, 188, 189, 190, 192, 193, 198]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 200 schedule 13581 (start 28) gridRef13x219 := runRef13x219

theorem grid : Lift.gate 200 15 28 frame split 109472
    (Carrier.stop 200 schedule gridRef13x219) = true := by decide +kernel

theorem entered : Lift.Entry rule 109472 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-24,-29,45,58⟩ 199 28 109472
    (Carrier.stop 200 schedule gridRef13x219) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 109472 ≤ 199 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 109472 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 198 [11, 24, 37, 50, 63, 75, 77, 78, 80, 89, 92, 93, 94, 96, 97, 98, 99, 100, 101, 102, 103, 105, 117, 130, 143, 156, 169, 171, 172, 176, 177, 179, 180, 181, 182, 184, 185, 188, 189, 190, 192, 193, 198]

theorem transferred : RawEntry witness split 109472 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 109472 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 109472 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=109472) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (109472+i)) 972 (2,-2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=109472) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 199 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 109472 frame ∧
      Highway (fun i => orbit v (109472+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=199) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x219
