import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x169 172 0xc00d00000100000000000000100000100200000000100200000000100000000100000100000000100000100200300000100200000000000100200000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400000100200300400000000000000000100000000000100200000000100200300000000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 11 "" 16384 1975
#last_grid gridRef13x169 runRef13x169

namespace Ref13x169
def rule := Lift.literal 171 [11, 24, 37, 50, 63, 75, 76, 77, 81, 82, 85, 86, 87, 89, 90, 91, 92, 93, 98, 103, 117, 131, 132, 135, 136, 137, 140, 144, 146, 147, 149, 151, 152, 154, 155, 158, 159, 162, 164, 165, 166, 167, 169]
def split : Second.Split 11 := ⟨7,5,10,1,4,1,rfl,rfl,rfl⟩
def frame : Frame := ⟨(20,-8),.east⟩
def schedule := 0xc00d00000100000000000000100000100200000000100200000000100000000100000100000000100000100200300000100200000000000100200000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400000100200300400000000000000000100000000000100200000000100200300000000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 172 schedule :=
  Lift.checked (k:=171) (rs:=[11, 24, 37, 50, 63, 75, 76, 77, 81, 82, 85, 86, 87, 89, 90, 91, 92, 93, 98, 103, 117, 131, 132, 135, 136, 137, 140, 144, 146, 147, 149, 151, 152, 154, 155, 158, 159, 162, 164, 165, 166, 167, 169]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=171) (rs:=[11, 24, 37, 50, 63, 75, 76, 77, 81, 82, 85, 86, 87, 89, 90, 91, 92, 93, 98, 103, 117, 131, 132, 135, 136, 137, 140, 144, 146, 147, 149, 151, 152, 154, 155, 158, 159, 162, 164, 165, 166, 167, 169]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 172 schedule 1975 (start 11) gridRef13x169 := runRef13x169

theorem grid : Lift.gate 172 17 11 frame split 21656
    (Carrier.stop 172 schedule gridRef13x169) = true := by decide +kernel

theorem entered : Lift.Entry rule 21656 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-7,-13,29,26⟩ 171 11 21656
    (Carrier.stop 172 schedule gridRef13x169) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 21656 ≤ 171 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 21656 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 169 [11, 24, 37, 50, 63, 75, 76, 77, 81, 82, 85, 86, 87, 89, 90, 91, 92, 93, 98, 103, 117, 131, 132, 135, 136, 137, 140, 144, 146, 147, 149, 151, 152, 154, 155, 158, 159, 162, 164, 165, 166, 167, 169]

theorem transferred : RawEntry witness split 21656 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 21656 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 21656 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=21656) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (21656+i)) 972 (2,-2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=21656) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 171 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 21656 frame ∧
      Highway (fun i => orbit v (21656+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=171) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x169
