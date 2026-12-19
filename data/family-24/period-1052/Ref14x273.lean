import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef14x273 183 0xd00000100000000000100000100000100200000000100000000100000100000000000100200000100000100200300000100000000000000100200300400000100200000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100000100000100000100200000000100200000000100200300000000100200300000000100000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 14 "" 16384 5628
#last_grid gridRef14x273 runRef14x273

namespace Ref14x273
def rule := Lift.literal 182 [12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 90, 91, 95, 96, 99, 100, 103, 105, 107, 109, 123, 136, 137, 138, 141, 146, 147, 148, 149, 151, 155, 157, 160, 161, 162, 164, 166, 167, 169, 170, 173, 175, 177, 178, 179, 181]
def split : Second.Split 12 := ⟨1,10,0,8,0,12,rfl,rfl,rfl⟩
def frame : Frame := ⟨(26,9),.north⟩
def schedule := 0xd00000100000000000100000100000100200000000100000000100000100000000000100200000100000100200300000100000000000000100200300400000100200000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100000100000100000100200000000100200000000100200300000000100200300000000100000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 183 schedule :=
  Lift.checked (k:=182) (rs:=[12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 90, 91, 95, 96, 99, 100, 103, 105, 107, 109, 123, 136, 137, 138, 141, 146, 147, 148, 149, 151, 155, 157, 160, 161, 162, 164, 166, 167, 169, 170, 173, 175, 177, 178, 179, 181]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=182) (rs:=[12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 90, 91, 95, 96, 99, 100, 103, 105, 107, 109, 123, 136, 137, 138, 141, 146, 147, 148, 149, 151, 155, 157, 160, 161, 162, 164, 166, 167, 169, 170, 173, 175, 177, 178, 179, 181]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 183 schedule 5628 (start 14) gridRef14x273 := runRef14x273

theorem grid : Lift.gate 183 21 14 frame split 55939
    (Carrier.stop 183 schedule gridRef14x273) = true := by decide +kernel

theorem entered : Lift.Entry rule 55939 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-10,-18,40,37⟩ 182 14 55939
    (Carrier.stop 183 schedule gridRef14x273) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 55939 ≤ 182 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 55939 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 181 [12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 90, 91, 95, 96, 99, 100, 103, 105, 107, 109, 123, 136, 137, 138, 141, 146, 147, 148, 149, 151, 155, 157, 160, 161, 162, 164, 166, 167, 169, 170, 173, 175, 177, 178, 179, 181]

theorem transferred : RawEntry witness split 55939 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 55939 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 55939 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=55939) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (55939+i)) 1052 (2,2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=55939) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 182 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 55939 frame ∧
      Highway (fun i => orbit v (55939+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=182) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref14x273
