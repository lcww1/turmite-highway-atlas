import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x158 185 0xc00d00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00000000000000000000000000100000000100000000000000100000100200300400000000000100200300400000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 25 "" 16384 5823
#last_grid gridRef13x158 runRef13x158

namespace Ref13x158
def rule := Lift.literal 184 [11, 24, 37, 50, 63, 76, 81, 82, 83, 88, 90, 91, 92, 93, 95, 96, 98, 99, 100, 101, 102, 103, 104, 105, 117, 130, 143, 156, 169, 182]
def split : Second.Split 11 := ⟨7,6,9,1,3,2,rfl,rfl,rfl⟩
def frame : Frame := ⟨(17,4),.north⟩
def schedule := 0xc00d00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00000000000000000000000000100000000100000000000000100000100200300400000000000100200300400000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 185 schedule :=
  Lift.checked (k:=184) (rs:=[11, 24, 37, 50, 63, 76, 81, 82, 83, 88, 90, 91, 92, 93, 95, 96, 98, 99, 100, 101, 102, 103, 104, 105, 117, 130, 143, 156, 169, 182]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=184) (rs:=[11, 24, 37, 50, 63, 76, 81, 82, 83, 88, 90, 91, 92, 93, 95, 96, 98, 99, 100, 101, 102, 103, 104, 105, 117, 130, 143, 156, 169, 182]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 185 schedule 5823 (start 25) gridRef13x158 := runRef13x158

theorem grid : Lift.gate 185 28 25 frame split 56205
    (Carrier.stop 185 schedule gridRef13x158) = true := by decide +kernel

theorem entered : Lift.Entry rule 56205 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-21,-24,42,45⟩ 184 25 56205
    (Carrier.stop 185 schedule gridRef13x158) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 56205 ≤ 184 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 56205 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 105 [11, 24, 37, 50, 63, 76, 81, 82, 83, 88, 90, 91, 92, 93, 95, 96, 98, 99, 100, 101, 102, 103, 104, 105]

theorem transferred : RawEntry witness split 56205 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 56205 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 56205 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=56205) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (56205+i)) 972 (2,2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=56205) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 184 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 56205 frame ∧
      Highway (fun i => orbit v (56205+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=184) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x158
