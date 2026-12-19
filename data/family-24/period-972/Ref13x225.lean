import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x225 198 0xc00d00e00000000000000000100000100000100200000000100200300000000100000000000100200000000100000100200300400500600700800900a00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00000000100200000100200000100000000000100200300000100000000100200000000100200300400500000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 23 "" 16384 5437
#last_grid gridRef13x225 runRef13x225

namespace Ref13x225
def rule := Lift.literal 197 [11, 24, 37, 50, 63, 76, 77, 83, 84, 87, 88, 90, 94, 95, 96, 98, 101, 104, 105, 117, 130, 143, 156, 167, 169, 170, 173, 174, 175, 177, 178, 182, 183, 186, 188, 190, 191, 192, 193, 194]
def split : Second.Split 11 := ⟨7,1,2,1,8,9,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-10,-15),.south⟩
def schedule := 0xc00d00e00000000000000000100000100000100200000000100200300000000100000000000100200000000100000100200300400500600700800900a00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00000000100200000100200000100000000000100200300000100000000100200000000100200300400500000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 198 schedule :=
  Lift.checked (k:=197) (rs:=[11, 24, 37, 50, 63, 76, 77, 83, 84, 87, 88, 90, 94, 95, 96, 98, 101, 104, 105, 117, 130, 143, 156, 167, 169, 170, 173, 174, 175, 177, 178, 182, 183, 186, 188, 190, 191, 192, 193, 194]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=197) (rs:=[11, 24, 37, 50, 63, 76, 77, 83, 84, 87, 88, 90, 94, 95, 96, 98, 101, 104, 105, 117, 130, 143, 156, 167, 169, 170, 173, 174, 175, 177, 178, 182, 183, 186, 188, 190, 191, 192, 193, 194]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 198 schedule 5437 (start 23) gridRef13x225 := runRef13x225

theorem grid : Lift.gate 198 17 23 frame split 55663
    (Carrier.stop 198 schedule gridRef13x225) = true := by decide +kernel

theorem entered : Lift.Entry rule 55663 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-19,-20,38,45⟩ 197 23 55663
    (Carrier.stop 198 schedule gridRef13x225) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 55663 ≤ 197 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 55663 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 194 [11, 24, 37, 50, 63, 76, 77, 83, 84, 87, 88, 90, 94, 95, 96, 98, 101, 104, 105, 117, 130, 143, 156, 167, 169, 170, 173, 174, 175, 177, 178, 182, 183, 186, 188, 190, 191, 192, 193, 194]

theorem transferred : RawEntry witness split 55663 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 55663 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 55663 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=55663) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (55663+i)) 972 (-2,-2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=55663) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 197 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 55663 frame ∧
      Highway (fun i => orbit v (55663+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=197) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x225
