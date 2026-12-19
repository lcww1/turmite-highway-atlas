import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x237 183 0xc00d00000000000000100000000100000100200000100000000000000100200300400500600700000100200000000100200300400500600700800000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00000000100200000100200000100000000000100200300000100000000100200000000100200300400500000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 23 "" 16384 5697
#last_grid gridRef13x237 runRef13x237

namespace Ref13x237
def rule := Lift.literal 182 [11, 24, 37, 50, 63, 76, 77, 83, 84, 87, 88, 90, 94, 95, 96, 98, 101, 104, 105, 117, 130, 143, 152, 153, 156, 164, 165, 166, 167, 169, 172, 174, 175, 177, 178, 179, 180]
def split : Second.Split 11 := ⟨7,0,2,1,9,9,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-10,-15),.south⟩
def schedule := 0xc00d00000000000000100000000100000100200000100000000000000100200300400500600700000100200000000100200300400500600700800000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00000000100200000100200000100000000000100200300000100000000100200000000100200300400500000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 183 schedule :=
  Lift.checked (k:=182) (rs:=[11, 24, 37, 50, 63, 76, 77, 83, 84, 87, 88, 90, 94, 95, 96, 98, 101, 104, 105, 117, 130, 143, 152, 153, 156, 164, 165, 166, 167, 169, 172, 174, 175, 177, 178, 179, 180]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=182) (rs:=[11, 24, 37, 50, 63, 76, 77, 83, 84, 87, 88, 90, 94, 95, 96, 98, 101, 104, 105, 117, 130, 143, 152, 153, 156, 164, 165, 166, 167, 169, 172, 174, 175, 177, 178, 179, 180]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 183 schedule 5697 (start 23) gridRef13x237 := runRef13x237

theorem grid : Lift.gate 183 15 23 frame split 57667
    (Carrier.stop 183 schedule gridRef13x237) = true := by decide +kernel

theorem entered : Lift.Entry rule 57667 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-19,-18,40,43⟩ 182 23 57667
    (Carrier.stop 183 schedule gridRef13x237) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 57667 ≤ 182 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 57667 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 180 [11, 24, 37, 50, 63, 76, 77, 83, 84, 87, 88, 90, 94, 95, 96, 98, 101, 104, 105, 117, 130, 143, 152, 153, 156, 164, 165, 166, 167, 169, 172, 174, 175, 177, 178, 179, 180]

theorem transferred : RawEntry witness split 57667 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 57667 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 57667 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=57667) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (57667+i)) 972 (-2,-2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=57667) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 182 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 57667 frame ∧
      Highway (fun i => orbit v (57667+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=182) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x237
