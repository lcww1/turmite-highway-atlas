import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef16x911 232 0xf01001101200000100000000100000100000100200000000100000100000000100200000100200000100200000000000100200300400000100200300400000100000100000100000000000100200000100000100000000100200300400500600000100000000100000100000100200300400500600700800900000100200300000100000100000000000100000000000000000100000000100200300400500600000100200300000000000100200300000100200000100200300400500000000100200300400500600000000000000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e 21 "" 16384 8866
#last_grid gridRef16x911 runRef16x911

namespace Ref16x911
def rule := Lift.literal 231 [14, 30, 46, 62, 78, 93, 94, 95, 96, 97, 104, 105, 111, 114, 118, 119, 120, 124, 131, 132, 134, 135, 136, 137, 138, 140, 141, 142, 144, 146, 150, 160, 162, 164, 165, 167, 174, 175, 177, 179, 182, 183, 184, 186, 188, 190, 195, 200, 201, 202, 205, 208, 211, 212, 214, 216, 217, 220, 222, 224, 225, 227]
def split : Second.Split 14 := ⟨4,8,11,7,4,3,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-5,-22),.south⟩
def schedule := 0xf01001101200000100000000100000100000100200000000100000100000000100200000100200000100200000000000100200300400000100200300400000100000100000100000000000100200000100000100000000100200300400500600000100000000100000100000100200300400500600700800900000100200300000100000100000000000100000000000000000100000000100200300400500600000100200300000000000100200300000100200000100200300400500000000100200300400500600000000000000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e

theorem valid : Carrier.Law rule 232 schedule :=
  Lift.checked (k:=231) (rs:=[14, 30, 46, 62, 78, 93, 94, 95, 96, 97, 104, 105, 111, 114, 118, 119, 120, 124, 131, 132, 134, 135, 136, 137, 138, 140, 141, 142, 144, 146, 150, 160, 162, 164, 165, 167, 174, 175, 177, 179, 182, 183, 184, 186, 188, 190, 195, 200, 201, 202, 205, 208, 211, 212, 214, 216, 217, 220, 222, 224, 225, 227]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 14 rule :=
  Lift.compatible (k:=231) (rs:=[14, 30, 46, 62, 78, 93, 94, 95, 96, 97, 104, 105, 111, 114, 118, 119, 120, 124, 131, 132, 134, 135, 136, 137, 138, 140, 141, 142, 144, 146, 150, 160, 162, 164, 165, 167, 174, 175, 177, 179, 182, 183, 184, 186, 188, 190, 195, 200, 201, 202, 205, 208, 211, 212, 214, 216, 217, 220, 222, 224, 225, 227]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 232 schedule 8866 (start 21) gridRef16x911 := runRef16x911

theorem grid : Lift.gate 232 13 21 frame split 83317
    (Carrier.stop 232 schedule gridRef16x911) = true := by decide +kernel

theorem entered : Lift.Entry rule 83317 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-17,-23,45,40⟩ 231 21 83317
    (Carrier.stop 232 schedule gridRef16x911) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 83317 ≤ 231 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 83317 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 227 [14, 30, 46, 62, 78, 93, 94, 95, 96, 97, 104, 105, 111, 114, 118, 119, 120, 124, 131, 132, 134, 135, 136, 137, 138, 140, 141, 142, 144, 146, 150, 160, 162, 164, 165, 167, 174, 175, 177, 179, 182, 183, 184, 186, 188, 190, 195, 200, 201, 202, 205, 208, 211, 212, 214, 216, 217, 220, 222, 224, 225, 227]

theorem transferred : RawEntry witness split 83317 frame ∧ Lift.Compatible 14 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 83317 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 83317 (Lift.period 14) = turns split :=
  Lift.order (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=83317) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (83317+i)) 1212 (-2,-2) :=
  Lift.carried (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=83317) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 231 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 83317 frame ∧
      Highway (fun i => orbit v (83317+i)) (Lift.period 14) (twice frame.unit) :=
  Completion.every (B:=231) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref16x911
