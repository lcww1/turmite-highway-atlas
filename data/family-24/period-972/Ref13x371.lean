import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x371 209 0xc00000100000000100000000100200000100000000000000100200300400500000100200300000000000000100000000000000000000000000100000000000100200300000100000100200300400500000000000100200300000100200000100000100000000000000100000000000100000100200300000100000000100200300400500600700800000100200300400500600700800900a00b00000100200000000000000100000100200300400500600700000100200300400000000000100000100200000000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 21 "" 16384 11652
#last_grid gridRef13x371 runRef13x371

namespace Ref13x371
def rule := Lift.literal 208 [11, 24, 37, 50, 63, 75, 76, 77, 80, 82, 83, 84, 89, 97, 99, 100, 101, 102, 105, 117, 126, 127, 129, 133, 135, 136, 137, 139, 140, 141, 142, 144, 146, 149, 153, 154, 155, 161, 163, 167, 168, 169, 171, 172, 173, 174, 175, 176, 177, 178, 180, 181, 182, 183, 187, 193, 194, 195, 196, 198, 201, 202, 204, 205, 207]
def split : Second.Split 11 := ⟨3,0,11,5,9,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-3,-20),.south⟩
def schedule := 0xc00000100000000100000000100200000100000000000000100200300400500000100200300000000000000100000000000000000000000000100000000000100200300000100000100200300400500000000000100200300000100200000100000100000000000000100000000000100000100200300000100000000100200300400500600700800000100200300400500600700800900a00b00000100200000000000000100000100200300400500600700000100200300400000000000100000100200000000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 209 schedule :=
  Lift.checked (k:=208) (rs:=[11, 24, 37, 50, 63, 75, 76, 77, 80, 82, 83, 84, 89, 97, 99, 100, 101, 102, 105, 117, 126, 127, 129, 133, 135, 136, 137, 139, 140, 141, 142, 144, 146, 149, 153, 154, 155, 161, 163, 167, 168, 169, 171, 172, 173, 174, 175, 176, 177, 178, 180, 181, 182, 183, 187, 193, 194, 195, 196, 198, 201, 202, 204, 205, 207]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=208) (rs:=[11, 24, 37, 50, 63, 75, 76, 77, 80, 82, 83, 84, 89, 97, 99, 100, 101, 102, 105, 117, 126, 127, 129, 133, 135, 136, 137, 139, 140, 141, 142, 144, 146, 149, 153, 154, 155, 161, 163, 167, 168, 169, 171, 172, 173, 174, 175, 176, 177, 178, 180, 181, 182, 183, 187, 193, 194, 195, 196, 198, 201, 202, 204, 205, 207]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 209 schedule 11652 (start 21) gridRef13x371 := runRef13x371

theorem grid : Lift.gate 209 18 21 frame split 92345
    (Carrier.stop 209 schedule gridRef13x371) = true := by decide +kernel

theorem entered : Lift.Entry rule 92345 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-17,-26,51,43⟩ 208 21 92345
    (Carrier.stop 209 schedule gridRef13x371) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 92345 ≤ 208 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 92345 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 207 [11, 24, 37, 50, 63, 75, 76, 77, 80, 82, 83, 84, 89, 97, 99, 100, 101, 102, 105, 117, 126, 127, 129, 133, 135, 136, 137, 139, 140, 141, 142, 144, 146, 149, 153, 154, 155, 161, 163, 167, 168, 169, 171, 172, 173, 174, 175, 176, 177, 178, 180, 181, 182, 183, 187, 193, 194, 195, 196, 198, 201, 202, 204, 205, 207]

theorem transferred : RawEntry witness split 92345 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 92345 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 92345 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=92345) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (92345+i)) 972 (-2,-2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=92345) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 208 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 92345 frame ∧
      Highway (fun i => orbit v (92345+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=208) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x371
