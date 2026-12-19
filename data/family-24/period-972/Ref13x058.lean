import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x058 211 0xc00000000000100200000100200000100000100200000100200300400000000100200000000000000000000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00000000000000000100200000100200000100000100200000100200300400000000100200000000000000000000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 31 "" 16384 10739
#last_grid gridRef13x058 runRef13x058

namespace Ref13x058
def rule := Lift.literal 210 [11, 24, 37, 50, 63, 75, 76, 77, 78, 79, 80, 81, 84, 85, 90, 93, 95, 98, 101, 102, 103, 104, 105, 117, 130, 143, 156, 169, 181, 182, 183, 184, 185, 186, 187, 190, 191, 196, 199, 201, 204, 207, 208, 209]
def split : Second.Split 11 := ⟨0,4,10,8,5,1,rfl,rfl,rfl⟩
def frame : Frame := ⟨(25,16),.north⟩
def schedule := 0xc00000000000100200000100200000100000100200000100200300400000000100200000000000000000000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00000000000000000100200000100200000100000100200000100200300400000000100200000000000000000000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 211 schedule :=
  Lift.checked (k:=210) (rs:=[11, 24, 37, 50, 63, 75, 76, 77, 78, 79, 80, 81, 84, 85, 90, 93, 95, 98, 101, 102, 103, 104, 105, 117, 130, 143, 156, 169, 181, 182, 183, 184, 185, 186, 187, 190, 191, 196, 199, 201, 204, 207, 208, 209]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=210) (rs:=[11, 24, 37, 50, 63, 75, 76, 77, 78, 79, 80, 81, 84, 85, 90, 93, 95, 98, 101, 102, 103, 104, 105, 117, 130, 143, 156, 169, 181, 182, 183, 184, 185, 186, 187, 190, 191, 196, 199, 201, 204, 207, 208, 209]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 211 schedule 10739 (start 31) gridRef13x058 := runRef13x058

theorem grid : Lift.gate 211 13 31 frame split 88265
    (Carrier.stop 211 schedule gridRef13x058) = true := by decide +kernel

theorem entered : Lift.Entry rule 88265 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-27,-28,56,46⟩ 210 31 88265
    (Carrier.stop 211 schedule gridRef13x058) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 88265 ≤ 210 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 88265 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 105 [11, 24, 37, 50, 63, 75, 76, 77, 78, 79, 80, 81, 84, 85, 90, 93, 95, 98, 101, 102, 103, 104, 105]

theorem transferred : RawEntry witness split 88265 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 88265 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 88265 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=88265) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (88265+i)) 972 (2,2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=88265) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 210 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 88265 frame ∧
      Highway (fun i => orbit v (88265+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=210) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x058
