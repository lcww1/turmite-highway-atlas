import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x462 239 0xc00d00000100200300000100200300400500000000000000000000000100200000100200000000100200300400500000100000000000100200000100000000100200300400500000000100200300400500000000100200000100200300400500600700800000000100000100000100000000000100200300000100000000000100200300400500600000000100200000000100200300000000100000000100200300000100000100000100200000100000000000100200000000000000000100000100200000000000100200000000000000100000100000000100000000000100000100200300400000100000100200000100000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 21 "" 16384 17941
#last_grid gridRef13x462 runRef13x462

namespace Ref13x462
def rule := Lift.literal 238 [11, 24, 37, 50, 63, 75, 76, 78, 81, 83, 88, 90, 91, 92, 94, 95, 97, 99, 100, 101, 102, 105, 106, 107, 110, 112, 113, 114, 115, 116, 119, 120, 121, 123, 126, 128, 130, 134, 135, 137, 138, 142, 143, 146, 147, 154, 155, 156, 158, 162, 163, 164, 166, 168, 170, 171, 180, 183, 184, 190, 191, 197, 198, 200, 203, 204, 205, 207, 213, 214, 217, 220, 221, 222, 223, 224, 225, 226, 232, 236]
def split : Second.Split 11 := ⟨5,1,5,3,8,6,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-2,-19),.south⟩
def schedule := 0xc00d00000100200300000100200300400500000000000000000000000100200000100200000000100200300400500000100000000000100200000100000000100200300400500000000100200300400500000000100200000100200300400500600700800000000100000100000100000000000100200300000100000000000100200300400500600000000100200000000100200300000000100000000100200300000100000100000100200000100000000000100200000000000000000100000100200000000000100200000000000000100000100000000100000000000100000100200300400000100000100200000100000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 239 schedule :=
  Lift.checked (k:=238) (rs:=[11, 24, 37, 50, 63, 75, 76, 78, 81, 83, 88, 90, 91, 92, 94, 95, 97, 99, 100, 101, 102, 105, 106, 107, 110, 112, 113, 114, 115, 116, 119, 120, 121, 123, 126, 128, 130, 134, 135, 137, 138, 142, 143, 146, 147, 154, 155, 156, 158, 162, 163, 164, 166, 168, 170, 171, 180, 183, 184, 190, 191, 197, 198, 200, 203, 204, 205, 207, 213, 214, 217, 220, 221, 222, 223, 224, 225, 226, 232, 236]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=238) (rs:=[11, 24, 37, 50, 63, 75, 76, 78, 81, 83, 88, 90, 91, 92, 94, 95, 97, 99, 100, 101, 102, 105, 106, 107, 110, 112, 113, 114, 115, 116, 119, 120, 121, 123, 126, 128, 130, 134, 135, 137, 138, 142, 143, 146, 147, 154, 155, 156, 158, 162, 163, 164, 166, 168, 170, 171, 180, 183, 184, 190, 191, 197, 198, 200, 203, 204, 205, 207, 213, 214, 217, 220, 221, 222, 223, 224, 225, 226, 232, 236]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 239 schedule 17941 (start 21) gridRef13x462 := runRef13x462

theorem grid : Lift.gate 239 16 21 frame split 90999
    (Carrier.stop 239 schedule gridRef13x462) = true := by decide +kernel

theorem entered : Lift.Entry rule 90999 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-17,-23,45,46⟩ 238 21 90999
    (Carrier.stop 239 schedule gridRef13x462) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 90999 ≤ 238 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 90999 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 236 [11, 24, 37, 50, 63, 75, 76, 78, 81, 83, 88, 90, 91, 92, 94, 95, 97, 99, 100, 101, 102, 105, 106, 107, 110, 112, 113, 114, 115, 116, 119, 120, 121, 123, 126, 128, 130, 134, 135, 137, 138, 142, 143, 146, 147, 154, 155, 156, 158, 162, 163, 164, 166, 168, 170, 171, 180, 183, 184, 190, 191, 197, 198, 200, 203, 204, 205, 207, 213, 214, 217, 220, 221, 222, 223, 224, 225, 226, 232, 236]

theorem transferred : RawEntry witness split 90999 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 90999 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 90999 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=90999) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (90999+i)) 972 (-2,-2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=90999) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 238 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 90999 frame ∧
      Highway (fun i => orbit v (90999+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=238) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x462
