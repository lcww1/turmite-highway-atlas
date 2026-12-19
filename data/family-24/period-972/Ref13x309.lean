import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x309 124 0xc00000000100200300400500600700000000100200300400500600000000000100000100000100200000000000000000000100200000000000100200300000000100200300000100000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 14 "" 16384 2673
#last_grid gridRef13x309 runRef13x309

namespace Ref13x309
def rule := Lift.literal 123 [11, 24, 37, 50, 63, 75, 77, 81, 82, 86, 87, 88, 91, 92, 93, 94, 95, 96, 99, 101, 103, 104, 105, 112, 113, 121, 122]
def split : Second.Split 11 := ⟨6,4,2,2,5,9,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-6,-11),.south⟩
def schedule := 0xc00000000100200300400500600700000000100200300400500600000000000100000100000100200000000000000000000100200000000000100200300000000100200300000100000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 124 schedule :=
  Lift.checked (k:=123) (rs:=[11, 24, 37, 50, 63, 75, 77, 81, 82, 86, 87, 88, 91, 92, 93, 94, 95, 96, 99, 101, 103, 104, 105, 112, 113, 121, 122]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=123) (rs:=[11, 24, 37, 50, 63, 75, 77, 81, 82, 86, 87, 88, 91, 92, 93, 94, 95, 96, 99, 101, 103, 104, 105, 112, 113, 121, 122]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 124 schedule 2673 (start 14) gridRef13x309 := runRef13x309

theorem grid : Lift.gate 124 13 14 frame split 28019
    (Carrier.stop 124 schedule gridRef13x309) = true := by decide +kernel

theorem entered : Lift.Entry rule 28019 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-10,-12,33,27⟩ 123 14 28019
    (Carrier.stop 124 schedule gridRef13x309) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 28019 ≤ 123 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 28019 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 122 [11, 24, 37, 50, 63, 75, 77, 81, 82, 86, 87, 88, 91, 92, 93, 94, 95, 96, 99, 101, 103, 104, 105, 112, 113, 121, 122]

theorem transferred : RawEntry witness split 28019 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 28019 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 28019 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=28019) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (28019+i)) 972 (-2,-2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=28019) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 123 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 28019 frame ∧
      Highway (fun i => orbit v (28019+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=123) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x309
