import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x455 122 0xc00d00e00f00000100200300400500600700800900a00b00000000100200300000100000100200300400000100200300000100200300400500000000100200300400000000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 11 "" 16384 1047
#last_grid gridRef13x455 runRef13x455

namespace Ref13x455
def rule := Lift.literal 121 [11, 24, 37, 50, 63, 75, 76, 77, 82, 83, 89, 93, 98, 100, 104, 105, 117]
def split : Second.Split 11 := ⟨3,7,11,5,2,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(0,-17),.south⟩
def schedule := 0xc00d00e00f00000100200300400500600700800900a00b00000000100200300000100000100200300400000100200300000100200300400500000000100200300400000000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 122 schedule :=
  Lift.checked (k:=121) (rs:=[11, 24, 37, 50, 63, 75, 76, 77, 82, 83, 89, 93, 98, 100, 104, 105, 117]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=121) (rs:=[11, 24, 37, 50, 63, 75, 76, 77, 82, 83, 89, 93, 98, 100, 104, 105, 117]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 122 schedule 1047 (start 11) gridRef13x455 := runRef13x455

theorem grid : Lift.gate 122 13 11 frame split 13079
    (Carrier.stop 122 schedule gridRef13x455) = true := by decide +kernel

theorem entered : Lift.Entry rule 13079 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-7,-18,21,24⟩ 121 11 13079
    (Carrier.stop 122 schedule gridRef13x455) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 13079 ≤ 121 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 13079 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 105 [11, 24, 37, 50, 63, 75, 76, 77, 82, 83, 89, 93, 98, 100, 104, 105]

theorem transferred : RawEntry witness split 13079 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 13079 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 13079 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=13079) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (13079+i)) 972 (-2,-2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=13079) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 121 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 13079 frame ∧
      Highway (fun i => orbit v (13079+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=121) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x455
