import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x647 227 0xe00000000100200300000000100000000100200300400000100000000100000100200300000000100200000100200000100200300400500000000000000000100200300000100200300400500600000100200300000000100200300000000000100200300400500600700000000100200300000100200000100200000000100200000000100000100000000000000100000100200000000000000100200000100000100200000000000100000100000000100000000100000100000000000000100200300400000000100200000000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 22 "" 16384 14451
#last_grid gridRef15x647 runRef15x647

namespace Ref15x647
def rule := Lift.literal 226 [13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 125, 126, 127, 130, 132, 133, 134, 135, 137, 139, 140, 143, 144, 147, 150, 154, 155, 163, 164, 165, 169, 170, 174, 181, 185, 186, 187, 188, 189, 195, 198, 201, 202, 206, 208, 209, 211, 216, 217, 219, 220, 224, 225]
def split : Second.Split 13 := ⟨7,1,10,3,10,3,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-6,-17),.south⟩
def schedule := 0xe00000000100200300000000100000000100200300400000100000000100000100200300000000100200000100200000100200300400500000000000000000100200300000100200300400500600000100200300000000100200300000000000100200300400500600700000000100200300000100200000100200000000100200000000100000100000000000000100000100200000000000000100200000100000100200000000000100000100000000100000000100000100000000000000100200300400000000100200000000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 227 schedule :=
  Lift.checked (k:=226) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 125, 126, 127, 130, 132, 133, 134, 135, 137, 139, 140, 143, 144, 147, 150, 154, 155, 163, 164, 165, 169, 170, 174, 181, 185, 186, 187, 188, 189, 195, 198, 201, 202, 206, 208, 209, 211, 216, 217, 219, 220, 224, 225]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=226) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 125, 126, 127, 130, 132, 133, 134, 135, 137, 139, 140, 143, 144, 147, 150, 154, 155, 163, 164, 165, 169, 170, 174, 181, 185, 186, 187, 188, 189, 195, 198, 201, 202, 206, 208, 209, 211, 216, 217, 219, 220, 224, 225]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 227 schedule 14451 (start 22) gridRef15x647 := runRef15x647

theorem grid : Lift.gate 227 15 22 frame split 97379
    (Carrier.stop 227 schedule gridRef15x647) = true := by decide +kernel

theorem entered : Lift.Entry rule 97379 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-18,-20,45,42⟩ 226 22 97379
    (Carrier.stop 227 schedule gridRef15x647) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 97379 ≤ 226 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 97379 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 225 [13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 125, 126, 127, 130, 132, 133, 134, 135, 137, 139, 140, 143, 144, 147, 150, 154, 155, 163, 164, 165, 169, 170, 174, 181, 185, 186, 187, 188, 189, 195, 198, 201, 202, 206, 208, 209, 211, 216, 217, 219, 220, 224, 225]

theorem transferred : RawEntry witness split 97379 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 97379 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 97379 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=97379) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (97379+i)) 1132 (-2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=97379) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 226 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 97379 frame ∧
      Highway (fun i => orbit v (97379+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=226) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x647
