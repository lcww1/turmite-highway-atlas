import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x417 186 0xc00d00000000000000100000000000000000000100000100000100200000000000100200000000100200300000100000000100200000000100200300400000000100200300000100000100200000000000100200300000000000100200300400500600700800000100200300400500600700800900a00b00000100200000000000000100000100200300400500600700000100200300400000000000100000100200000000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 11 "" 16384 3696
#last_grid gridRef13x417 runRef13x417

namespace Ref13x417
def rule := Lift.literal 185 [11, 24, 37, 50, 63, 75, 76, 77, 80, 82, 83, 84, 89, 97, 99, 100, 101, 102, 105, 117, 126, 127, 128, 132, 133, 134, 137, 139, 143, 144, 149, 150, 153, 154, 156, 160, 161, 164, 165, 166, 169, 171, 173, 174, 175, 176, 177, 178, 180, 181, 182, 183]
def split : Second.Split 11 := ⟨3,4,9,5,5,2,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-1,-18),.south⟩
def schedule := 0xc00d00000000000000100000000000000000000100000100000100200000000000100200000000100200300000100000000100200000000100200300400000000100200300000100000100200000000000100200300000000000100200300400500600700800000100200300400500600700800900a00b00000100200000000000000100000100200300400500600700000100200300400000000000100000100200000000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 186 schedule :=
  Lift.checked (k:=185) (rs:=[11, 24, 37, 50, 63, 75, 76, 77, 80, 82, 83, 84, 89, 97, 99, 100, 101, 102, 105, 117, 126, 127, 128, 132, 133, 134, 137, 139, 143, 144, 149, 150, 153, 154, 156, 160, 161, 164, 165, 166, 169, 171, 173, 174, 175, 176, 177, 178, 180, 181, 182, 183]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=185) (rs:=[11, 24, 37, 50, 63, 75, 76, 77, 80, 82, 83, 84, 89, 97, 99, 100, 101, 102, 105, 117, 126, 127, 128, 132, 133, 134, 137, 139, 143, 144, 149, 150, 153, 154, 156, 160, 161, 164, 165, 166, 169, 171, 173, 174, 175, 176, 177, 178, 180, 181, 182, 183]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 186 schedule 3696 (start 11) gridRef13x417 := runRef13x417

theorem grid : Lift.gate 186 13 11 frame split 33281
    (Carrier.stop 186 schedule gridRef13x417) = true := by decide +kernel

theorem entered : Lift.Entry rule 33281 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-7,-19,30,33⟩ 185 11 33281
    (Carrier.stop 186 schedule gridRef13x417) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 33281 ≤ 185 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 33281 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 183 [11, 24, 37, 50, 63, 75, 76, 77, 80, 82, 83, 84, 89, 97, 99, 100, 101, 102, 105, 117, 126, 127, 128, 132, 133, 134, 137, 139, 143, 144, 149, 150, 153, 154, 156, 160, 161, 164, 165, 166, 169, 171, 173, 174, 175, 176, 177, 178, 180, 181, 182, 183]

theorem transferred : RawEntry witness split 33281 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 33281 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 33281 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=33281) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (33281+i)) 972 (-2,-2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=33281) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 185 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 33281 frame ∧
      Highway (fun i => orbit v (33281+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=185) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x417
