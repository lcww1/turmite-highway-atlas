import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x336 120 0xc00d00000100200300400500600700800900a00b00000100200300000100000100200000100000000000000000000000000100200000100000000100000000000000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 11 "" 16384 1791
#last_grid gridRef13x336 runRef13x336

namespace Ref13x336
def rule := Lift.literal 119 [11, 24, 37, 50, 63, 75, 76, 77, 78, 79, 81, 82, 84, 87, 88, 89, 90, 91, 92, 93, 94, 96, 99, 101, 105, 117]
def split : Second.Split 11 := ⟨6,1,11,2,8,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(0,-17),.south⟩
def schedule := 0xc00d00000100200300400500600700800900a00b00000100200300000100000100200000100000000000000000000000000100200000100000000100000000000000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 120 schedule :=
  Lift.checked (k:=119) (rs:=[11, 24, 37, 50, 63, 75, 76, 77, 78, 79, 81, 82, 84, 87, 88, 89, 90, 91, 92, 93, 94, 96, 99, 101, 105, 117]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=119) (rs:=[11, 24, 37, 50, 63, 75, 76, 77, 78, 79, 81, 82, 84, 87, 88, 89, 90, 91, 92, 93, 94, 96, 99, 101, 105, 117]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 120 schedule 1791 (start 11) gridRef13x336 := runRef13x336

theorem grid : Lift.gate 120 13 11 frame split 20111
    (Carrier.stop 120 schedule gridRef13x336) = true := by decide +kernel

theorem entered : Lift.Entry rule 20111 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-7,-18,27,28⟩ 119 11 20111
    (Carrier.stop 120 schedule gridRef13x336) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 20111 ≤ 119 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 20111 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 105 [11, 24, 37, 50, 63, 75, 76, 77, 78, 79, 81, 82, 84, 87, 88, 89, 90, 91, 92, 93, 94, 96, 99, 101, 105]

theorem transferred : RawEntry witness split 20111 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 20111 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 20111 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=20111) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (20111+i)) 972 (-2,-2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=20111) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 119 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 20111 frame ∧
      Highway (fun i => orbit v (20111+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=119) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x336
