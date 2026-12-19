import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x341 216 0xc00d00000100000100000100000100000000000000000000000100200000100000100000100000000100200300000100000000100000000000100000000000000100200300400000000100000100000100000000100000000000100200000000100000000100200300400500000100200300400000000100000000100200300000100000100000100200000100000000000100200000000000000000100000100200000000000100200000000000000100000100000000100000000000100000100200300400000100000100200000100000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 21 "" 16384 11925
#last_grid gridRef13x341 runRef13x341

namespace Ref13x341
def rule := Lift.literal 215 [11, 24, 37, 50, 63, 75, 76, 78, 81, 83, 88, 90, 91, 92, 94, 95, 97, 99, 100, 101, 102, 105, 106, 107, 110, 112, 113, 114, 115, 116, 119, 120, 121, 123, 126, 128, 130, 134, 135, 137, 138, 143, 149, 150, 152, 153, 156, 157, 158, 160, 161, 163, 165, 167, 168, 173, 174, 175, 176, 178, 179, 180, 182, 183, 185, 189, 190, 192, 194, 196, 199, 200, 201, 202, 203, 204, 205, 207, 209, 211, 213]
def split : Second.Split 11 := ⟨2,8,5,6,1,6,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-2,-19),.south⟩
def schedule := 0xc00d00000100000100000100000100000000000000000000000100200000100000100000100000000100200300000100000000100000000000100000000000000100200300400000000100000100000100000000100000000000100200000000100000000100200300400500000100200300400000000100000000100200300000100000100000100200000100000000000100200000000000000000100000100200000000000100200000000000000100000100000000100000000000100000100200300400000100000100200000100000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 216 schedule :=
  Lift.checked (k:=215) (rs:=[11, 24, 37, 50, 63, 75, 76, 78, 81, 83, 88, 90, 91, 92, 94, 95, 97, 99, 100, 101, 102, 105, 106, 107, 110, 112, 113, 114, 115, 116, 119, 120, 121, 123, 126, 128, 130, 134, 135, 137, 138, 143, 149, 150, 152, 153, 156, 157, 158, 160, 161, 163, 165, 167, 168, 173, 174, 175, 176, 178, 179, 180, 182, 183, 185, 189, 190, 192, 194, 196, 199, 200, 201, 202, 203, 204, 205, 207, 209, 211, 213]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=215) (rs:=[11, 24, 37, 50, 63, 75, 76, 78, 81, 83, 88, 90, 91, 92, 94, 95, 97, 99, 100, 101, 102, 105, 106, 107, 110, 112, 113, 114, 115, 116, 119, 120, 121, 123, 126, 128, 130, 134, 135, 137, 138, 143, 149, 150, 152, 153, 156, 157, 158, 160, 161, 163, 165, 167, 168, 173, 174, 175, 176, 178, 179, 180, 182, 183, 185, 189, 190, 192, 194, 196, 199, 200, 201, 202, 203, 204, 205, 207, 209, 211, 213]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 216 schedule 11925 (start 21) gridRef13x341 := runRef13x341

theorem grid : Lift.gate 216 14 21 frame split 72675
    (Carrier.stop 216 schedule gridRef13x341) = true := by decide +kernel

theorem entered : Lift.Entry rule 72675 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-17,-21,51,36⟩ 215 21 72675
    (Carrier.stop 216 schedule gridRef13x341) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 72675 ≤ 215 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 72675 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 213 [11, 24, 37, 50, 63, 75, 76, 78, 81, 83, 88, 90, 91, 92, 94, 95, 97, 99, 100, 101, 102, 105, 106, 107, 110, 112, 113, 114, 115, 116, 119, 120, 121, 123, 126, 128, 130, 134, 135, 137, 138, 143, 149, 150, 152, 153, 156, 157, 158, 160, 161, 163, 165, 167, 168, 173, 174, 175, 176, 178, 179, 180, 182, 183, 185, 189, 190, 192, 194, 196, 199, 200, 201, 202, 203, 204, 205, 207, 209, 211, 213]

theorem transferred : RawEntry witness split 72675 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 72675 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 72675 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=72675) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (72675+i)) 972 (-2,-2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=72675) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 215 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 72675 frame ∧
      Highway (fun i => orbit v (72675+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=215) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x341
