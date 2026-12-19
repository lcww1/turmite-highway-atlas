import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x486 251 0xe00f00000000000100200000100200300400500600000000100000100200300000100000100000000000000000000100000000000000100000100200300400000100200000000100200000100200300400500000000000100200300000000100200000000100200300400500600700000100000000100000000000000000100200300000000100200300400000000000100200000100200300400500600000100200000000100200300400500600700000000000000100200300400000100000000000000100200000100200300400500000000000000000000100000000100200000000100000100000100200000000100200000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 21 "" 16384 13601
#last_grid gridRef15x486 runRef15x486

namespace Ref15x486
def rule := Lift.literal 250 [13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 133, 141, 142, 145, 152, 155, 156, 157, 162, 163, 167, 168, 169, 170, 171, 173, 174, 176, 184, 185, 188, 189, 193, 194, 195, 201, 204, 205, 208, 213, 215, 216, 217, 218, 220, 221, 222, 223, 224, 225, 227, 229, 233, 235, 236, 243, 246, 247, 248]
def split : Second.Split 13 := ⟨2,10,10,8,1,3,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-8,-13),.south⟩
def schedule := 0xe00f00000000000100200000100200300400500600000000100000100200300000100000100000000000000000000100000000000000100000100200300400000100200000000100200000100200300400500000000000100200300000000100200000000100200300400500600700000100000000100000000000000000100200300000000100200300400000000000100200000100200300400500600000100200000000100200300400500600700000000000000100200300400000100000000000000100200000100200300400500000000000000000000100000000100200000000100000100000100200000000100200000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 251 schedule :=
  Lift.checked (k:=250) (rs:=[13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 133, 141, 142, 145, 152, 155, 156, 157, 162, 163, 167, 168, 169, 170, 171, 173, 174, 176, 184, 185, 188, 189, 193, 194, 195, 201, 204, 205, 208, 213, 215, 216, 217, 218, 220, 221, 222, 223, 224, 225, 227, 229, 233, 235, 236, 243, 246, 247, 248]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=250) (rs:=[13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 133, 141, 142, 145, 152, 155, 156, 157, 162, 163, 167, 168, 169, 170, 171, 173, 174, 176, 184, 185, 188, 189, 193, 194, 195, 201, 204, 205, 208, 213, 215, 216, 217, 218, 220, 221, 222, 223, 224, 225, 227, 229, 233, 235, 236, 243, 246, 247, 248]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 251 schedule 13601 (start 21) gridRef15x486 := runRef15x486

theorem grid : Lift.gate 251 13 21 frame split 83263
    (Carrier.stop 251 schedule gridRef15x486) = true := by decide +kernel

theorem entered : Lift.Entry rule 83263 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-17,-14,40,38⟩ 250 21 83263
    (Carrier.stop 251 schedule gridRef15x486) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 83263 ≤ 250 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 83263 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 248 [13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 133, 141, 142, 145, 152, 155, 156, 157, 162, 163, 167, 168, 169, 170, 171, 173, 174, 176, 184, 185, 188, 189, 193, 194, 195, 201, 204, 205, 208, 213, 215, 216, 217, 218, 220, 221, 222, 223, 224, 225, 227, 229, 233, 235, 236, 243, 246, 247, 248]

theorem transferred : RawEntry witness split 83263 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 83263 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 83263 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=83263) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (83263+i)) 1132 (-2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=83263) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 250 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 83263 frame ∧
      Highway (fun i => orbit v (83263+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=250) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x486
