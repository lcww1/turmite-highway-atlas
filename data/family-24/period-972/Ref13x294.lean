import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x294 173 0xc00000000000100000100200300000000000000000000100200000100200000000000000000000000100000000100000100200000000100000000100200300000100000100000100200000100000000000100200000000000000000100000100200000000000100200000000000000100000100000000100000000000100000100200300400000100000100200000100000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 15 "" 16384 4991
#last_grid gridRef13x294 runRef13x294

namespace Ref13x294
def rule := Lift.literal 172 [11, 24, 37, 50, 63, 75, 76, 78, 81, 83, 88, 90, 91, 92, 94, 95, 97, 99, 100, 101, 102, 105, 106, 107, 110, 112, 113, 114, 115, 116, 119, 120, 121, 123, 126, 128, 130, 134, 135, 137, 138, 141, 143, 144, 146, 147, 148, 149, 150, 151, 152, 155, 158, 159, 160, 161, 162, 163, 167, 169, 170, 171]
def split : Second.Split 11 := ⟨6,5,5,2,4,6,rfl,rfl,rfl⟩
def frame : Frame := ⟨(0,-17),.south⟩
def schedule := 0xc00000000000100000100200300000000000000000000100200000100200000000000000000000000100000000100000100200000000100000000100200300000100000100000100200000100000000000100200000000000000000100000100200000000000100200000000000000100000100000000100000000000100000100200300400000100000100200000100000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 173 schedule :=
  Lift.checked (k:=172) (rs:=[11, 24, 37, 50, 63, 75, 76, 78, 81, 83, 88, 90, 91, 92, 94, 95, 97, 99, 100, 101, 102, 105, 106, 107, 110, 112, 113, 114, 115, 116, 119, 120, 121, 123, 126, 128, 130, 134, 135, 137, 138, 141, 143, 144, 146, 147, 148, 149, 150, 151, 152, 155, 158, 159, 160, 161, 162, 163, 167, 169, 170, 171]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=172) (rs:=[11, 24, 37, 50, 63, 75, 76, 78, 81, 83, 88, 90, 91, 92, 94, 95, 97, 99, 100, 101, 102, 105, 106, 107, 110, 112, 113, 114, 115, 116, 119, 120, 121, 123, 126, 128, 130, 134, 135, 137, 138, 141, 143, 144, 146, 147, 148, 149, 150, 151, 152, 155, 158, 159, 160, 161, 162, 163, 167, 169, 170, 171]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 173 schedule 4991 (start 15) gridRef13x294 := runRef13x294

theorem grid : Lift.gate 173 13 15 frame split 34563
    (Carrier.stop 173 schedule gridRef13x294) = true := by decide +kernel

theorem entered : Lift.Entry rule 34563 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-11,-18,31,29⟩ 172 15 34563
    (Carrier.stop 173 schedule gridRef13x294) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 34563 ≤ 172 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 34563 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 171 [11, 24, 37, 50, 63, 75, 76, 78, 81, 83, 88, 90, 91, 92, 94, 95, 97, 99, 100, 101, 102, 105, 106, 107, 110, 112, 113, 114, 115, 116, 119, 120, 121, 123, 126, 128, 130, 134, 135, 137, 138, 141, 143, 144, 146, 147, 148, 149, 150, 151, 152, 155, 158, 159, 160, 161, 162, 163, 167, 169, 170, 171]

theorem transferred : RawEntry witness split 34563 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 34563 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 34563 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=34563) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (34563+i)) 972 (-2,-2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=34563) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 172 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 34563 frame ∧
      Highway (fun i => orbit v (34563+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=172) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x294
