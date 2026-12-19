import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x233 209 0xc00000100200300400500000000100200300400000100200300000000000100000000100200300400000100200000100200300400000000000100200000100200000000000000100200000000000100000000100200000100000100000000100000100200000100200000000100000000100200300000100000100000100200000100000000000100200000000000000000100000100200000000000100200000000000000100000100000000100000000000100000100200300400000100000100200000100000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 22 "" 16384 11450
#last_grid gridRef13x233 runRef13x233

namespace Ref13x233
def rule := Lift.literal 208 [11, 24, 37, 50, 63, 75, 76, 78, 81, 83, 88, 90, 91, 92, 94, 95, 97, 99, 100, 101, 102, 105, 106, 107, 110, 112, 113, 114, 115, 116, 119, 120, 121, 123, 126, 128, 130, 134, 135, 137, 138, 141, 144, 146, 147, 149, 151, 154, 155, 157, 158, 159, 162, 163, 164, 165, 168, 171, 172, 173, 178, 181, 186, 187, 189, 190, 191, 195, 200, 201, 207]
def split : Second.Split 11 := ⟨7,0,6,1,9,5,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-1,-18),.south⟩
def schedule := 0xc00000100200300400500000000100200300400000100200300000000000100000000100200300400000100200000100200300400000000000100200000100200000000000000100200000000000100000000100200000100000100000000100000100200000100200000000100000000100200300000100000100000100200000100000000000100200000000000000000100000100200000000000100200000000000000100000100000000100000000000100000100200300400000100000100200000100000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 209 schedule :=
  Lift.checked (k:=208) (rs:=[11, 24, 37, 50, 63, 75, 76, 78, 81, 83, 88, 90, 91, 92, 94, 95, 97, 99, 100, 101, 102, 105, 106, 107, 110, 112, 113, 114, 115, 116, 119, 120, 121, 123, 126, 128, 130, 134, 135, 137, 138, 141, 144, 146, 147, 149, 151, 154, 155, 157, 158, 159, 162, 163, 164, 165, 168, 171, 172, 173, 178, 181, 186, 187, 189, 190, 191, 195, 200, 201, 207]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=208) (rs:=[11, 24, 37, 50, 63, 75, 76, 78, 81, 83, 88, 90, 91, 92, 94, 95, 97, 99, 100, 101, 102, 105, 106, 107, 110, 112, 113, 114, 115, 116, 119, 120, 121, 123, 126, 128, 130, 134, 135, 137, 138, 141, 144, 146, 147, 149, 151, 154, 155, 157, 158, 159, 162, 163, 164, 165, 168, 171, 172, 173, 178, 181, 186, 187, 189, 190, 191, 195, 200, 201, 207]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 209 schedule 11450 (start 22) gridRef13x233 := runRef13x233

theorem grid : Lift.gate 209 13 22 frame split 69133
    (Carrier.stop 209 schedule gridRef13x233) = true := by decide +kernel

theorem entered : Lift.Entry rule 69133 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-18,-19,39,42⟩ 208 22 69133
    (Carrier.stop 209 schedule gridRef13x233) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 69133 ≤ 208 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 69133 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 207 [11, 24, 37, 50, 63, 75, 76, 78, 81, 83, 88, 90, 91, 92, 94, 95, 97, 99, 100, 101, 102, 105, 106, 107, 110, 112, 113, 114, 115, 116, 119, 120, 121, 123, 126, 128, 130, 134, 135, 137, 138, 141, 144, 146, 147, 149, 151, 154, 155, 157, 158, 159, 162, 163, 164, 165, 168, 171, 172, 173, 178, 181, 186, 187, 189, 190, 191, 195, 200, 201, 207]

theorem transferred : RawEntry witness split 69133 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 69133 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 69133 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=69133) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (69133+i)) 972 (-2,-2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=69133) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 208 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 69133 frame ∧
      Highway (fun i => orbit v (69133+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=208) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x233
