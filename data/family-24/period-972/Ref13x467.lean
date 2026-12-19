import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x467 119 0xc00000100200300400500600700800900a00b00000100200300000000100200300000100000100000000000100200300000000100200300400500600000100000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 11 "" 16384 1165
#last_grid gridRef13x467 runRef13x467

namespace Ref13x467
def rule := Lift.literal 118 [11, 24, 37, 50, 63, 75, 76, 78, 85, 86, 90, 91, 92, 94, 96, 100, 101, 105, 117]
def split : Second.Split 11 := ⟨3,8,11,5,1,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(0,-17),.south⟩
def schedule := 0xc00000100200300400500600700800900a00b00000100200300000000100200300000100000100000000000100200300000000100200300400500600000100000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 119 schedule :=
  Lift.checked (k:=118) (rs:=[11, 24, 37, 50, 63, 75, 76, 78, 85, 86, 90, 91, 92, 94, 96, 100, 101, 105, 117]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=118) (rs:=[11, 24, 37, 50, 63, 75, 76, 78, 85, 86, 90, 91, 92, 94, 96, 100, 101, 105, 117]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 119 schedule 1165 (start 11) gridRef13x467 := runRef13x467

theorem grid : Lift.gate 119 13 11 frame split 14835
    (Carrier.stop 119 schedule gridRef13x467) = true := by decide +kernel

theorem entered : Lift.Entry rule 14835 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-7,-18,25,24⟩ 118 11 14835
    (Carrier.stop 119 schedule gridRef13x467) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 14835 ≤ 118 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 14835 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 105 [11, 24, 37, 50, 63, 75, 76, 78, 85, 86, 90, 91, 92, 94, 96, 100, 101, 105]

theorem transferred : RawEntry witness split 14835 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 14835 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 14835 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=14835) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (14835+i)) 972 (-2,-2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=14835) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 118 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 14835 frame ∧
      Highway (fun i => orbit v (14835+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=118) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x467
