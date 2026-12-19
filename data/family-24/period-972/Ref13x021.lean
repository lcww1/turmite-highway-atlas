import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x021 173 0xc00d00e00f00000000000000100000100200300000100000100000000000000000000000100200300400500000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00e00f00000100000100000000100200300400500600700000000000000100000000000000100000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 24 "" 16384 5727
#last_grid gridRef13x021 runRef13x021

namespace Ref13x021
def rule := Lift.literal 172 [11, 24, 37, 50, 63, 78, 80, 81, 82, 83, 85, 86, 87, 88, 96, 97, 99, 101, 117, 130, 143, 149, 150, 151, 152, 153, 154, 155, 157, 159, 163, 165, 166, 167, 168]
def split : Second.Split 11 := ⟨8,8,2,0,1,9,rfl,rfl,rfl⟩
def frame : Frame := ⟨(10,-24),.east⟩
def schedule := 0xc00d00e00f00000000000000100000100200300000100000100000000000000000000000100200300400500000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00e00f00000100000100000000100200300400500600700000000000000100000000000000100000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 173 schedule :=
  Lift.checked (k:=172) (rs:=[11, 24, 37, 50, 63, 78, 80, 81, 82, 83, 85, 86, 87, 88, 96, 97, 99, 101, 117, 130, 143, 149, 150, 151, 152, 153, 154, 155, 157, 159, 163, 165, 166, 167, 168]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=172) (rs:=[11, 24, 37, 50, 63, 78, 80, 81, 82, 83, 85, 86, 87, 88, 96, 97, 99, 101, 117, 130, 143, 149, 150, 151, 152, 153, 154, 155, 157, 159, 163, 165, 166, 167, 168]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 173 schedule 5727 (start 24) gridRef13x021 := runRef13x021

theorem grid : Lift.gate 173 16 24 frame split 58072
    (Carrier.stop 173 schedule gridRef13x021) = true := by decide +kernel

theorem entered : Lift.Entry rule 58072 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-20,-28,39,44⟩ 172 24 58072
    (Carrier.stop 173 schedule gridRef13x021) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 58072 ≤ 172 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 58072 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 168 [11, 24, 37, 50, 63, 78, 80, 81, 82, 83, 85, 86, 87, 88, 96, 97, 99, 101, 117, 130, 143, 149, 150, 151, 152, 153, 154, 155, 157, 159, 163, 165, 166, 167, 168]

theorem transferred : RawEntry witness split 58072 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 58072 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 58072 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=58072) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (58072+i)) 972 (2,-2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=58072) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 172 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 58072 frame ∧
      Highway (fun i => orbit v (58072+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=172) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x021
