import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x086 133 0xc00d00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200000100000100200300400000000100000000000100200300400500600700800900000000100000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 30 "" 16384 4569
#last_grid gridRef13x086 runRef13x086

namespace Ref13x086
def rule := Lift.literal 132 [11, 24, 37, 50, 63, 75, 77, 78, 88, 89, 90, 92, 93, 98, 100, 103, 117, 130]
def split : Second.Split 11 := ⟨0,7,2,8,2,9,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-9,24),.north⟩
def schedule := 0xc00d00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200000100000100200300400000000100000000000100200300400500600700800900000000100000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 133 schedule :=
  Lift.checked (k:=132) (rs:=[11, 24, 37, 50, 63, 75, 77, 78, 88, 89, 90, 92, 93, 98, 100, 103, 117, 130]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=132) (rs:=[11, 24, 37, 50, 63, 75, 77, 78, 88, 89, 90, 92, 93, 98, 100, 103, 117, 130]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 133 schedule 4569 (start 30) gridRef13x086 := runRef13x086

theorem grid : Lift.gate 133 13 30 frame split 50929
    (Carrier.stop 133 schedule gridRef13x086) = true := by decide +kernel

theorem entered : Lift.Entry rule 50929 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-26,-12,41,38⟩ 132 30 50929
    (Carrier.stop 133 schedule gridRef13x086) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 50929 ≤ 132 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 50929 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 105 [11, 24, 37, 50, 63, 75, 77, 78, 88, 89, 90, 92, 93, 98, 100, 103]

theorem transferred : RawEntry witness split 50929 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 50929 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 50929 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=50929) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (50929+i)) 972 (2,2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=50929) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 132 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 50929 frame ∧
      Highway (fun i => orbit v (50929+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=132) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x086
