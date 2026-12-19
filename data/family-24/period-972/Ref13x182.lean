import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x182 188 0xc00000100000100200300400500600700800000000000100000000000000100000100000100200000000000000100200000000100200300400000100200300400500000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00000000100000100200000100000100200000000100200000000000100200000000000100000000000100200000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 20 "" 16384 6126
#last_grid gridRef13x182 runRef13x182

namespace Ref13x182
def rule := Lift.literal 187 [11, 24, 37, 50, 63, 76, 79, 80, 81, 83, 84, 85, 88, 89, 90, 93, 94, 97, 99, 102, 104, 105, 117, 130, 143, 149, 154, 155, 158, 159, 160, 161, 164, 166, 168, 169, 170, 171, 173, 174, 175, 184, 186]
def split : Second.Split 11 := ⟨7,4,9,1,5,2,rfl,rfl,rfl⟩
def frame : Frame := ⟨(3,-16),.south⟩
def schedule := 0xc00000100000100200300400500600700800000000000100000000000000100000100000100200000000000000100200000000100200300400000100200300400500000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00000000100000100200000100000100200000000100200000000000100200000000000100000000000100200000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 188 schedule :=
  Lift.checked (k:=187) (rs:=[11, 24, 37, 50, 63, 76, 79, 80, 81, 83, 84, 85, 88, 89, 90, 93, 94, 97, 99, 102, 104, 105, 117, 130, 143, 149, 154, 155, 158, 159, 160, 161, 164, 166, 168, 169, 170, 171, 173, 174, 175, 184, 186]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=187) (rs:=[11, 24, 37, 50, 63, 76, 79, 80, 81, 83, 84, 85, 88, 89, 90, 93, 94, 97, 99, 102, 104, 105, 117, 130, 143, 149, 154, 155, 158, 159, 160, 161, 164, 166, 168, 169, 170, 171, 173, 174, 175, 184, 186]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 188 schedule 6126 (start 20) gridRef13x182 := runRef13x182

theorem grid : Lift.gate 188 13 20 frame split 54349
    (Carrier.stop 188 schedule gridRef13x182) = true := by decide +kernel

theorem entered : Lift.Entry rule 54349 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-16,-17,36,42⟩ 187 20 54349
    (Carrier.stop 188 schedule gridRef13x182) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 54349 ≤ 187 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 54349 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 186 [11, 24, 37, 50, 63, 76, 79, 80, 81, 83, 84, 85, 88, 89, 90, 93, 94, 97, 99, 102, 104, 105, 117, 130, 143, 149, 154, 155, 158, 159, 160, 161, 164, 166, 168, 169, 170, 171, 173, 174, 175, 184, 186]

theorem transferred : RawEntry witness split 54349 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 54349 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 54349 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=54349) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (54349+i)) 972 (-2,-2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=54349) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 187 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 54349 frame ∧
      Highway (fun i => orbit v (54349+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=187) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x182
