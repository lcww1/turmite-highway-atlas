import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x095 185 0xc00d00000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000000100000000000100200300000000000100200300000100000100000000100000000100000100000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 18 "" 16384 8439
#last_grid gridRef13x095 runRef13x095

namespace Ref13x095
def rule := Lift.literal 184 [11, 24, 37, 50, 63, 75, 76, 78, 80, 81, 83, 84, 86, 88, 92, 93, 94, 98, 99, 100, 102, 103, 117, 130, 143, 156, 169, 181, 182]
def split : Second.Split 11 := ⟨8,2,0,0,7,11,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-13,5),.west⟩
def schedule := 0xc00d00000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000000100000000000100200300000000000100200300000100000100000000100000000100000100000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 185 schedule :=
  Lift.checked (k:=184) (rs:=[11, 24, 37, 50, 63, 75, 76, 78, 80, 81, 83, 84, 86, 88, 92, 93, 94, 98, 99, 100, 102, 103, 117, 130, 143, 156, 169, 181, 182]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=184) (rs:=[11, 24, 37, 50, 63, 75, 76, 78, 80, 81, 83, 84, 86, 88, 92, 93, 94, 98, 99, 100, 102, 103, 117, 130, 143, 156, 169, 181, 182]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 185 schedule 8439 (start 18) gridRef13x095 := runRef13x095

theorem grid : Lift.gate 185 25 18 frame split 74126
    (Carrier.stop 185 schedule gridRef13x095) = true := by decide +kernel

theorem entered : Lift.Entry rule 74126 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-14,-22,47,41⟩ 184 18 74126
    (Carrier.stop 185 schedule gridRef13x095) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 74126 ≤ 184 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 74126 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 105 [11, 24, 37, 50, 63, 75, 76, 78, 80, 81, 83, 84, 86, 88, 92, 93, 94, 98, 99, 100, 102, 103]

theorem transferred : RawEntry witness split 74126 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 74126 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 74126 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=74126) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (74126+i)) 972 (-2,2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=74126) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 184 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 74126 frame ∧
      Highway (fun i => orbit v (74126+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=184) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x095
