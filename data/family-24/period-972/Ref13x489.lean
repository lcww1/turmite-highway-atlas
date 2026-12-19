import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x489 228 0xc00d00000000000000000000100200000000100000100000100000100200000000100200000100200000000000100200000000000100000000100000100000100200000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000000100000100000000000100200000000000000100000000100000100000000000000000100200000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 25 "" 16384 10276
#last_grid gridRef13x489 runRef13x489

namespace Ref13x489
def rule := Lift.literal 227 [11, 24, 37, 50, 63, 77, 80, 81, 82, 83, 84, 86, 88, 89, 91, 92, 93, 94, 97, 98, 99, 101, 103, 104, 117, 130, 143, 156, 169, 183, 186, 188, 190, 191, 193, 194, 195, 198, 199, 200, 203, 206, 207, 210, 212, 214, 216, 217, 220, 221, 222, 223, 224, 225]
def split : Second.Split 11 := ⟨4,9,2,4,0,9,rfl,rfl,rfl⟩
def frame : Frame := ⟨(14,19),.north⟩
def schedule := 0xc00d00000000000000000000100200000000100000100000100000100200000000100200000100200000000000100200000000000100000000100000100000100200000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000000100000100000000000100200000000000000100000000100000100000000000000000100200000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 228 schedule :=
  Lift.checked (k:=227) (rs:=[11, 24, 37, 50, 63, 77, 80, 81, 82, 83, 84, 86, 88, 89, 91, 92, 93, 94, 97, 98, 99, 101, 103, 104, 117, 130, 143, 156, 169, 183, 186, 188, 190, 191, 193, 194, 195, 198, 199, 200, 203, 206, 207, 210, 212, 214, 216, 217, 220, 221, 222, 223, 224, 225]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=227) (rs:=[11, 24, 37, 50, 63, 77, 80, 81, 82, 83, 84, 86, 88, 89, 91, 92, 93, 94, 97, 98, 99, 101, 103, 104, 117, 130, 143, 156, 169, 183, 186, 188, 190, 191, 193, 194, 195, 198, 199, 200, 203, 206, 207, 210, 212, 214, 216, 217, 220, 221, 222, 223, 224, 225]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 228 schedule 10276 (start 25) gridRef13x489 := runRef13x489

theorem grid : Lift.gate 228 14 25 frame split 71979
    (Carrier.stop 228 schedule gridRef13x489) = true := by decide +kernel

theorem entered : Lift.Entry rule 71979 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-21,-15,39,37⟩ 227 25 71979
    (Carrier.stop 228 schedule gridRef13x489) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 71979 ≤ 227 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 71979 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 225 [11, 24, 37, 50, 63, 77, 80, 81, 82, 83, 84, 86, 88, 89, 91, 92, 93, 94, 97, 98, 99, 101, 103, 104, 117, 130, 143, 156, 169, 183, 186, 188, 190, 191, 193, 194, 195, 198, 199, 200, 203, 206, 207, 210, 212, 214, 216, 217, 220, 221, 222, 223, 224, 225]

theorem transferred : RawEntry witness split 71979 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 71979 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 71979 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=71979) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (71979+i)) 972 (2,2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=71979) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 227 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 71979 frame ∧
      Highway (fun i => orbit v (71979+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=227) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x489
