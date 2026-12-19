import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x227 234 0xe00000100000000000100200300000100200000000100200000100000000100200300000000000000000100200000000100000000100200000000000100200300400000100200000100000100200300000000100200300400500600700800000000100200300000000000100000100200000000000100000100000100200300400500600000100200000000100200300400500600700000000000000100200300400000100000000000000100200000100200300400500000000000000000000100000000100200000000100000100000100200000000100200000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 22 "" 16384 8193
#last_grid gridRef15x227 runRef15x227

namespace Ref15x227
def rule := Lift.literal 233 [13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 133, 141, 142, 145, 152, 154, 156, 157, 158, 161, 163, 164, 165, 169, 170, 179, 180, 184, 186, 189, 194, 195, 196, 199, 200, 202, 203, 206, 207, 208, 209, 210, 214, 215, 217, 220, 221, 224, 228, 229, 230, 232]
def split : Second.Split 13 := ⟨9,7,10,1,4,3,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-8,-13),.south⟩
def schedule := 0xe00000100000000000100200300000100200000000100200000100000000100200300000000000000000100200000000100000000100200000000000100200300400000100200000100000100200300000000100200300400500600700800000000100200300000000000100000100200000000000100000100000100200300400500600000100200000000100200300400500600700000000000000100200300400000100000000000000100200000100200300400500000000000000000000100000000100200000000100000100000100200000000100200000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 234 schedule :=
  Lift.checked (k:=233) (rs:=[13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 133, 141, 142, 145, 152, 154, 156, 157, 158, 161, 163, 164, 165, 169, 170, 179, 180, 184, 186, 189, 194, 195, 196, 199, 200, 202, 203, 206, 207, 208, 209, 210, 214, 215, 217, 220, 221, 224, 228, 229, 230, 232]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=233) (rs:=[13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 133, 141, 142, 145, 152, 154, 156, 157, 158, 161, 163, 164, 165, 169, 170, 179, 180, 184, 186, 189, 194, 195, 196, 199, 200, 202, 203, 206, 207, 208, 209, 210, 214, 215, 217, 220, 221, 224, 228, 229, 230, 232]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 234 schedule 8193 (start 22) gridRef15x227 := runRef15x227

theorem grid : Lift.gate 234 13 22 frame split 57679
    (Carrier.stop 234 schedule gridRef15x227) = true := by decide +kernel

theorem entered : Lift.Entry rule 57679 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-18,-14,36,33⟩ 233 22 57679
    (Carrier.stop 234 schedule gridRef15x227) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 57679 ≤ 233 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 57679 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 232 [13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 133, 141, 142, 145, 152, 154, 156, 157, 158, 161, 163, 164, 165, 169, 170, 179, 180, 184, 186, 189, 194, 195, 196, 199, 200, 202, 203, 206, 207, 208, 209, 210, 214, 215, 217, 220, 221, 224, 228, 229, 230, 232]

theorem transferred : RawEntry witness split 57679 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 57679 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 57679 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=57679) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (57679+i)) 1132 (-2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=57679) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 233 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 57679 frame ∧
      Highway (fun i => orbit v (57679+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=233) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x227
