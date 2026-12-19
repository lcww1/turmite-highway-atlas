import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x022 149 0xc00d00e00f01000000100000100200300000000000000000100200000100000000100200300400500600700800900000100200300400500600700800900a00b00000100200300400000000000000100200300000000000100200300000000100200300000000100200300000000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 11 "" 16384 2443
#last_grid gridRef13x022 runRef13x022

namespace Ref13x022
def rule := Lift.literal 148 [11, 24, 37, 50, 63, 75, 76, 77, 81, 82, 86, 87, 91, 92, 93, 97, 98, 99, 100, 105, 117, 127, 128, 130, 133, 134, 135, 136, 137, 141, 143]
def split : Second.Split 11 := ⟨0,1,10,8,8,1,rfl,rfl,rfl⟩
def frame : Frame := ⟨(22,-10),.east⟩
def schedule := 0xc00d00e00f01000000100000100200300000000000000000100200000100000000100200300400500600700800900000100200300400500600700800900a00b00000100200300400000000000000100200300000000000100200300000000100200300000000100200300000000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 149 schedule :=
  Lift.checked (k:=148) (rs:=[11, 24, 37, 50, 63, 75, 76, 77, 81, 82, 86, 87, 91, 92, 93, 97, 98, 99, 100, 105, 117, 127, 128, 130, 133, 134, 135, 136, 137, 141, 143]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=148) (rs:=[11, 24, 37, 50, 63, 75, 76, 77, 81, 82, 86, 87, 91, 92, 93, 97, 98, 99, 100, 105, 117, 127, 128, 130, 133, 134, 135, 136, 137, 141, 143]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 149 schedule 2443 (start 11) gridRef13x022 := runRef13x022

theorem grid : Lift.gate 149 17 11 frame split 28504
    (Carrier.stop 149 schedule gridRef13x022) = true := by decide +kernel

theorem entered : Lift.Entry rule 28504 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-7,-15,31,31⟩ 148 11 28504
    (Carrier.stop 149 schedule gridRef13x022) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 28504 ≤ 148 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 28504 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 143 [11, 24, 37, 50, 63, 75, 76, 77, 81, 82, 86, 87, 91, 92, 93, 97, 98, 99, 100, 105, 117, 127, 128, 130, 133, 134, 135, 136, 137, 141, 143]

theorem transferred : RawEntry witness split 28504 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 28504 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 28504 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=28504) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (28504+i)) 972 (2,-2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=28504) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 148 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 28504 frame ∧
      Highway (fun i => orbit v (28504+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=148) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x022
