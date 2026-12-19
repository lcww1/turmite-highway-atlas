import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x528 124 0xc00d00e00f01001100000100200300400500600700800900a00b00000000100000100200000000100200300000100000100000000000000100200300400500600700000000000000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 11 "" 16384 1293
#last_grid gridRef13x528 runRef13x528

namespace Ref13x528
def rule := Lift.literal 123 [11, 24, 37, 50, 63, 75, 76, 77, 78, 79, 87, 88, 89, 90, 92, 94, 98, 99, 102, 104, 105, 117]
def split : Second.Split 11 := ⟨4,5,11,4,4,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(0,-17),.south⟩
def schedule := 0xc00d00e00f01001100000100200300400500600700800900a00b00000000100000100200000000100200300000100000100000000000000100200300400500600700000000000000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 124 schedule :=
  Lift.checked (k:=123) (rs:=[11, 24, 37, 50, 63, 75, 76, 77, 78, 79, 87, 88, 89, 90, 92, 94, 98, 99, 102, 104, 105, 117]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=123) (rs:=[11, 24, 37, 50, 63, 75, 76, 77, 78, 79, 87, 88, 89, 90, 92, 94, 98, 99, 102, 104, 105, 117]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 124 schedule 1293 (start 11) gridRef13x528 := runRef13x528

theorem grid : Lift.gate 124 13 11 frame split 14943
    (Carrier.stop 124 schedule gridRef13x528) = true := by decide +kernel

theorem entered : Lift.Entry rule 14943 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-7,-18,25,24⟩ 123 11 14943
    (Carrier.stop 124 schedule gridRef13x528) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 14943 ≤ 123 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 14943 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 105 [11, 24, 37, 50, 63, 75, 76, 77, 78, 79, 87, 88, 89, 90, 92, 94, 98, 99, 102, 104, 105]

theorem transferred : RawEntry witness split 14943 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 14943 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 14943 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=14943) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (14943+i)) 972 (-2,-2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=14943) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 123 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 14943 frame ∧
      Highway (fun i => orbit v (14943+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=123) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x528
