import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x013 141 0xc00000000000000000000000100200300400000100000000100200300400500600700000100200300400500600700800900a00b00c00d00000100200300400000100200300400000000000000000100000000000100200000000100200300000000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 11 "" 16384 1751
#last_grid gridRef13x013 runRef13x013

namespace Ref13x013
def rule := Lift.literal 140 [11, 24, 37, 50, 63, 75, 76, 77, 81, 82, 85, 86, 87, 89, 90, 91, 92, 93, 98, 103, 117, 125, 126, 128, 133, 134, 135, 136, 137, 138, 139]
def split : Second.Split 11 := ⟨8,8,10,0,1,1,rfl,rfl,rfl⟩
def frame : Frame := ⟨(18,-6),.east⟩
def schedule := 0xc00000000000000000000000100200300400000100000000100200300400500600700000100200300400500600700800900a00b00c00d00000100200300400000100200300400000000000000000100000000000100200000000100200300000000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 141 schedule :=
  Lift.checked (k:=140) (rs:=[11, 24, 37, 50, 63, 75, 76, 77, 81, 82, 85, 86, 87, 89, 90, 91, 92, 93, 98, 103, 117, 125, 126, 128, 133, 134, 135, 136, 137, 138, 139]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=140) (rs:=[11, 24, 37, 50, 63, 75, 76, 77, 81, 82, 85, 86, 87, 89, 90, 91, 92, 93, 98, 103, 117, 125, 126, 128, 133, 134, 135, 136, 137, 138, 139]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 141 schedule 1751 (start 11) gridRef13x013 := runRef13x013

theorem grid : Lift.gate 141 19 11 frame split 21028
    (Carrier.stop 141 schedule gridRef13x013) = true := by decide +kernel

theorem entered : Lift.Entry rule 21028 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-7,-13,31,28⟩ 140 11 21028
    (Carrier.stop 141 schedule gridRef13x013) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 21028 ≤ 140 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 21028 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 139 [11, 24, 37, 50, 63, 75, 76, 77, 81, 82, 85, 86, 87, 89, 90, 91, 92, 93, 98, 103, 117, 125, 126, 128, 133, 134, 135, 136, 137, 138, 139]

theorem transferred : RawEntry witness split 21028 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 21028 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 21028 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=21028) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (21028+i)) 972 (2,-2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=21028) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 140 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 21028 frame ∧
      Highway (fun i => orbit v (21028+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=140) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x013
