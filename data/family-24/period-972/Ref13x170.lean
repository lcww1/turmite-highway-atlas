import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x170 183 0xc00000100200000100200000100000000000100000100200000100000000000000100000100200000000100000100200300000100000000000100000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100000000000000000100200000000000000100000100200000100200300000000000100200000100000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 24 "" 16384 5955
#last_grid gridRef13x170 runRef13x170

namespace Ref13x170
def rule := Lift.literal 182 [11, 24, 37, 50, 63, 75, 76, 78, 81, 82, 83, 87, 90, 92, 93, 94, 95, 98, 99, 100, 101, 102, 104, 117, 130, 143, 145, 146, 147, 149, 153, 155, 156, 159, 161, 162, 163, 164, 166, 169, 171, 172, 173, 175, 178, 181]
def split : Second.Split 11 := ⟨1,4,2,7,5,9,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-10,-11),.south⟩
def schedule := 0xc00000100200000100200000100000000000100000100200000100000000000000100000100200000000100000100200300000100000000000100000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100000000000000000100200000000000000100000100200000100200300000000000100200000100000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 183 schedule :=
  Lift.checked (k:=182) (rs:=[11, 24, 37, 50, 63, 75, 76, 78, 81, 82, 83, 87, 90, 92, 93, 94, 95, 98, 99, 100, 101, 102, 104, 117, 130, 143, 145, 146, 147, 149, 153, 155, 156, 159, 161, 162, 163, 164, 166, 169, 171, 172, 173, 175, 178, 181]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=182) (rs:=[11, 24, 37, 50, 63, 75, 76, 78, 81, 82, 83, 87, 90, 92, 93, 94, 95, 98, 99, 100, 101, 102, 104, 117, 130, 143, 145, 146, 147, 149, 153, 155, 156, 159, 161, 162, 163, 164, 166, 169, 171, 172, 173, 175, 178, 181]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 183 schedule 5955 (start 24) gridRef13x170 := runRef13x170

theorem grid : Lift.gate 183 17 24 frame split 49699
    (Carrier.stop 183 schedule gridRef13x170) = true := by decide +kernel

theorem entered : Lift.Entry rule 49699 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-20,-16,36,39⟩ 182 24 49699
    (Carrier.stop 183 schedule gridRef13x170) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 49699 ≤ 182 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 49699 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 181 [11, 24, 37, 50, 63, 75, 76, 78, 81, 82, 83, 87, 90, 92, 93, 94, 95, 98, 99, 100, 101, 102, 104, 117, 130, 143, 145, 146, 147, 149, 153, 155, 156, 159, 161, 162, 163, 164, 166, 169, 171, 172, 173, 175, 178, 181]

theorem transferred : RawEntry witness split 49699 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 49699 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 49699 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=49699) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (49699+i)) 972 (-2,-2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=49699) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 182 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 49699 frame ∧
      Highway (fun i => orbit v (49699+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=182) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x170
