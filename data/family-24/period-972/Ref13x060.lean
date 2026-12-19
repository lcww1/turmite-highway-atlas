import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x060 197 0xc00000000000000100200000000000000000100200300000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00e00f01000000100200300400000100000100200300000000000000100200000000000000000100200300000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 15 "" 16384 3779
#last_grid gridRef13x060 runRef13x060

namespace Ref13x060
def rule := Lift.literal 196 [11, 24, 37, 50, 63, 75, 79, 80, 81, 82, 83, 86, 87, 88, 89, 93, 95, 100, 117, 130, 143, 156, 169, 181, 185, 186, 187, 188, 189, 192, 193, 194, 195]
def split : Second.Split 11 := ⟨0,5,0,8,4,11,rfl,rfl,rfl⟩
def frame : Frame := ⟨(19,18),.north⟩
def schedule := 0xc00000000000000100200000000000000000100200300000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00e00f01000000100200300400000100000100200300000000000000100200000000000000000100200300000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 197 schedule :=
  Lift.checked (k:=196) (rs:=[11, 24, 37, 50, 63, 75, 79, 80, 81, 82, 83, 86, 87, 88, 89, 93, 95, 100, 117, 130, 143, 156, 169, 181, 185, 186, 187, 188, 189, 192, 193, 194, 195]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=196) (rs:=[11, 24, 37, 50, 63, 75, 79, 80, 81, 82, 83, 86, 87, 88, 89, 93, 95, 100, 117, 130, 143, 156, 169, 181, 185, 186, 187, 188, 189, 192, 193, 194, 195]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 197 schedule 3779 (start 15) gridRef13x060 := runRef13x060

theorem grid : Lift.gate 197 13 15 frame split 37873
    (Carrier.stop 197 schedule gridRef13x060) = true := by decide +kernel

theorem entered : Lift.Entry rule 37873 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-11,-13,34,33⟩ 196 15 37873
    (Carrier.stop 197 schedule gridRef13x060) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 37873 ≤ 196 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 37873 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 105 [11, 24, 37, 50, 63, 75, 79, 80, 81, 82, 83, 86, 87, 88, 89, 93, 95, 100]

theorem transferred : RawEntry witness split 37873 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 37873 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 37873 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=37873) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (37873+i)) 972 (2,2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=37873) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 196 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 37873 frame ∧
      Highway (fun i => orbit v (37873+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=196) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x060
