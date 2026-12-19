import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x468 139 0xc00d00e00f01001101201300000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00000000000100000000000000000000100200300000000100200300000100200300400500000000000000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 17 "" 16384 2747
#last_grid gridRef13x468 runRef13x468

namespace Ref13x468
def rule := Lift.literal 138 [11, 24, 37, 50, 63, 76, 77, 78, 79, 80, 81, 87, 91, 92, 96, 97, 98, 99, 100, 101, 103, 104, 105, 117, 130]
def split : Second.Split 11 := ⟨3,9,0,5,0,11,rfl,rfl,rfl⟩
def frame : Frame := ⟨(16,-2),.east⟩
def schedule := 0xc00d00e00f01001101201300000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00000000000100000000000000000000100200300000000100200300000100200300400500000000000000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 139 schedule :=
  Lift.checked (k:=138) (rs:=[11, 24, 37, 50, 63, 76, 77, 78, 79, 80, 81, 87, 91, 92, 96, 97, 98, 99, 100, 101, 103, 104, 105, 117, 130]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=138) (rs:=[11, 24, 37, 50, 63, 76, 77, 78, 79, 80, 81, 87, 91, 92, 96, 97, 98, 99, 100, 101, 103, 104, 105, 117, 130]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 139 schedule 2747 (start 17) gridRef13x468 := runRef13x468

theorem grid : Lift.gate 139 22 17 frame split 29320
    (Carrier.stop 139 schedule gridRef13x468) = true := by decide +kernel

theorem entered : Lift.Entry rule 29320 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-13,-12,31,31⟩ 138 17 29320
    (Carrier.stop 139 schedule gridRef13x468) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 29320 ≤ 138 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 29320 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 105 [11, 24, 37, 50, 63, 76, 77, 78, 79, 80, 81, 87, 91, 92, 96, 97, 98, 99, 100, 101, 103, 104, 105]

theorem transferred : RawEntry witness split 29320 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 29320 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 29320 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=29320) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (29320+i)) 972 (2,-2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=29320) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 138 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 29320 frame ∧
      Highway (fun i => orbit v (29320+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=138) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x468
