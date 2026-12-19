import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x109 151 0xc00000000000100200300000000000000100000000100000100200000100000000100000000100200300400500600700800000100200300400500600700800900a00b00000100200300400000000000000100200300000000000100200300000000100200300000000100200300000000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 11 "" 16384 1505
#last_grid gridRef13x109 runRef13x109

namespace Ref13x109
def rule := Lift.literal 150 [11, 24, 37, 50, 63, 75, 76, 77, 81, 82, 86, 87, 91, 92, 93, 97, 98, 99, 100, 105, 117, 126, 127, 129, 130, 132, 135, 137, 138, 140, 141, 142, 143, 147, 148, 149]
def split : Second.Split 11 := ⟨8,0,10,0,9,1,rfl,rfl,rfl⟩
def frame : Frame := ⟨(18,-6),.east⟩
def schedule := 0xc00000000000100200300000000000000100000000100000100200000100000000100000000100200300400500600700800000100200300400500600700800900a00b00000100200300400000000000000100200300000000000100200300000000100200300000000100200300000000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 151 schedule :=
  Lift.checked (k:=150) (rs:=[11, 24, 37, 50, 63, 75, 76, 77, 81, 82, 86, 87, 91, 92, 93, 97, 98, 99, 100, 105, 117, 126, 127, 129, 130, 132, 135, 137, 138, 140, 141, 142, 143, 147, 148, 149]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=150) (rs:=[11, 24, 37, 50, 63, 75, 76, 77, 81, 82, 86, 87, 91, 92, 93, 97, 98, 99, 100, 105, 117, 126, 127, 129, 130, 132, 135, 137, 138, 140, 141, 142, 143, 147, 148, 149]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 151 schedule 1505 (start 11) gridRef13x109 := runRef13x109

theorem grid : Lift.gate 151 19 11 frame split 18316
    (Carrier.stop 151 schedule gridRef13x109) = true := by decide +kernel

theorem entered : Lift.Entry rule 18316 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-7,-13,27,27⟩ 150 11 18316
    (Carrier.stop 151 schedule gridRef13x109) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 18316 ≤ 150 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 18316 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 149 [11, 24, 37, 50, 63, 75, 76, 77, 81, 82, 86, 87, 91, 92, 93, 97, 98, 99, 100, 105, 117, 126, 127, 129, 130, 132, 135, 137, 138, 140, 141, 142, 143, 147, 148, 149]

theorem transferred : RawEntry witness split 18316 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 18316 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 18316 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=18316) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (18316+i)) 972 (2,-2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=18316) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 150 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 18316 frame ∧
      Highway (fun i => orbit v (18316+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=150) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x109
