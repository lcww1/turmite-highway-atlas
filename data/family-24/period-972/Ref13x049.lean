import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x049 168 0xc00000000000000100000100000100200300000000000000100200300000000000100200000000100000100000100200000000100200300400000000100200000100000000000100200300000100200300400500600700800900a00b00000000000100000100000100200000100000100000000100000000000100200300400500000000100200000000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 12 "" 16384 2293
#last_grid gridRef13x049 runRef13x049

namespace Ref13x049
def rule := Lift.literal 167 [11, 24, 37, 50, 63, 75, 76, 77, 80, 81, 87, 88, 89, 91, 92, 94, 96, 99, 101, 103, 104, 105, 117, 121, 122, 123, 125, 128, 129, 134, 135, 138, 140, 142, 143, 146, 147, 148, 152, 153, 154, 155, 159, 161, 163, 164, 165, 166]
def split : Second.Split 11 := ⟨8,5,10,0,4,1,rfl,rfl,rfl⟩
def frame : Frame := ⟨(18,-6),.east⟩
def schedule := 0xc00000000000000100000100000100200300000000000000100200300000000000100200000000100000100000100200000000100200300400000000100200000100000000000100200300000100200300400500600700800900a00b00000000000100000100000100200000100000100000000100000000000100200300400500000000100200000000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 168 schedule :=
  Lift.checked (k:=167) (rs:=[11, 24, 37, 50, 63, 75, 76, 77, 80, 81, 87, 88, 89, 91, 92, 94, 96, 99, 101, 103, 104, 105, 117, 121, 122, 123, 125, 128, 129, 134, 135, 138, 140, 142, 143, 146, 147, 148, 152, 153, 154, 155, 159, 161, 163, 164, 165, 166]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=167) (rs:=[11, 24, 37, 50, 63, 75, 76, 77, 80, 81, 87, 88, 89, 91, 92, 94, 96, 99, 101, 103, 104, 105, 117, 121, 122, 123, 125, 128, 129, 134, 135, 138, 140, 142, 143, 146, 147, 148, 152, 153, 154, 155, 159, 161, 163, 164, 165, 166]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 168 schedule 2293 (start 12) gridRef13x049 := runRef13x049

theorem grid : Lift.gate 168 21 12 frame split 25916
    (Carrier.stop 168 schedule gridRef13x049) = true := by decide +kernel

theorem entered : Lift.Entry rule 25916 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-8,-15,28,34⟩ 167 12 25916
    (Carrier.stop 168 schedule gridRef13x049) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 25916 ≤ 167 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 25916 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 166 [11, 24, 37, 50, 63, 75, 76, 77, 80, 81, 87, 88, 89, 91, 92, 94, 96, 99, 101, 103, 104, 105, 117, 121, 122, 123, 125, 128, 129, 134, 135, 138, 140, 142, 143, 146, 147, 148, 152, 153, 154, 155, 159, 161, 163, 164, 165, 166]

theorem transferred : RawEntry witness split 25916 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 25916 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 25916 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=25916) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (25916+i)) 972 (2,-2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=25916) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 167 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 25916 frame ∧
      Highway (fun i => orbit v (25916+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=167) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x049
