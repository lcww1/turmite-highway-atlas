import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x105 184 0xc00000000000100000100200000100000000100200000000000100000000100200300400000000100000100000100000100200000000000000000100000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300000100000000000100000000000000100000100200300400000000100200300400000100000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 18 "" 16384 3808
#last_grid gridRef13x105 runRef13x105

namespace Ref13x105
def rule := Lift.literal 183 [11, 24, 37, 50, 63, 75, 77, 82, 83, 88, 90, 91, 92, 93, 95, 96, 97, 99, 103, 117, 130, 143, 145, 146, 147, 148, 149, 152, 154, 156, 158, 159, 164, 165, 167, 168, 169, 172, 173, 175, 178, 180, 181, 182]
def split : Second.Split 11 := ⟨0,8,9,8,1,2,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-9,-14),.south⟩
def schedule := 0xc00000000000100000100200000100000000100200000000000100000000100200300400000000100000100000100000100200000000000000000100000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300000100000000000100000000000000100000100200300400000000100200300400000100000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 184 schedule :=
  Lift.checked (k:=183) (rs:=[11, 24, 37, 50, 63, 75, 77, 82, 83, 88, 90, 91, 92, 93, 95, 96, 97, 99, 103, 117, 130, 143, 145, 146, 147, 148, 149, 152, 154, 156, 158, 159, 164, 165, 167, 168, 169, 172, 173, 175, 178, 180, 181, 182]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=183) (rs:=[11, 24, 37, 50, 63, 75, 77, 82, 83, 88, 90, 91, 92, 93, 95, 96, 97, 99, 103, 117, 130, 143, 145, 146, 147, 148, 149, 152, 154, 156, 158, 159, 164, 165, 167, 168, 169, 172, 173, 175, 178, 180, 181, 182]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 184 schedule 3808 (start 18) gridRef13x105 := runRef13x105

theorem grid : Lift.gate 184 13 18 frame split 34481
    (Carrier.stop 184 schedule gridRef13x105) = true := by decide +kernel

theorem entered : Lift.Entry rule 34481 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-14,-15,28,34⟩ 183 18 34481
    (Carrier.stop 184 schedule gridRef13x105) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 34481 ≤ 183 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 34481 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 182 [11, 24, 37, 50, 63, 75, 77, 82, 83, 88, 90, 91, 92, 93, 95, 96, 97, 99, 103, 117, 130, 143, 145, 146, 147, 148, 149, 152, 154, 156, 158, 159, 164, 165, 167, 168, 169, 172, 173, 175, 178, 180, 181, 182]

theorem transferred : RawEntry witness split 34481 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 34481 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 34481 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=34481) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (34481+i)) 972 (-2,-2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=34481) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 183 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 34481 frame ∧
      Highway (fun i => orbit v (34481+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=183) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x105
