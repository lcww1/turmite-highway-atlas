import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x038 206 0xc00000000100200300000000000100200000100200300000000100000100200000100000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00000000100200300400000000000100000000100200300000000000100200300000000100000100200000100000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 23 "" 16384 9145
#last_grid gridRef13x038 runRef13x038

namespace Ref13x038
def rule := Lift.literal 205 [11, 24, 37, 50, 63, 76, 78, 81, 83, 84, 88, 89, 90, 94, 95, 97, 98, 99, 104, 105, 117, 130, 143, 156, 169, 182, 184, 187, 189, 190, 194, 197, 198, 199, 203, 204]
def split : Second.Split 11 := ⟨8,6,9,0,3,2,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-14,-17),.south⟩
def schedule := 0xc00000000100200300000000000100200000100200300000000100000100200000100000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00000000100200300400000000000100000000100200300000000000100200300000000100000100200000100000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 206 schedule :=
  Lift.checked (k:=205) (rs:=[11, 24, 37, 50, 63, 76, 78, 81, 83, 84, 88, 89, 90, 94, 95, 97, 98, 99, 104, 105, 117, 130, 143, 156, 169, 182, 184, 187, 189, 190, 194, 197, 198, 199, 203, 204]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=205) (rs:=[11, 24, 37, 50, 63, 76, 78, 81, 83, 84, 88, 89, 90, 94, 95, 97, 98, 99, 104, 105, 117, 130, 143, 156, 169, 182, 184, 187, 189, 190, 194, 197, 198, 199, 203, 204]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 206 schedule 9145 (start 23) gridRef13x038 := runRef13x038

theorem grid : Lift.gate 206 13 23 frame split 77379
    (Carrier.stop 206 schedule gridRef13x038) = true := by decide +kernel

theorem entered : Lift.Entry rule 77379 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-19,-18,43,44⟩ 205 23 77379
    (Carrier.stop 206 schedule gridRef13x038) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 77379 ≤ 205 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 77379 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 204 [11, 24, 37, 50, 63, 76, 78, 81, 83, 84, 88, 89, 90, 94, 95, 97, 98, 99, 104, 105, 117, 130, 143, 156, 169, 182, 184, 187, 189, 190, 194, 197, 198, 199, 203, 204]

theorem transferred : RawEntry witness split 77379 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 77379 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 77379 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=77379) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (77379+i)) 972 (-2,-2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=77379) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 205 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 77379 frame ∧
      Highway (fun i => orbit v (77379+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=205) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x038
