import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x521 234 0xe00000000100200000000100000100000100200000000100000000100200300400000100000000100000100200300000000100200000100200000100200300400500000000000000000100200300000100200300400500600000100200300000000100200300000000000100200300400500600700000000100200300000100200000100200000000100200000000100000100000000000000100000100200000000000000100200000100000100200000000000100000100000000100000000100000100000000000000100200300400000000100200000000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 22 "" 16384 15709
#last_grid gridRef15x521 runRef15x521

namespace Ref15x521
def rule := Lift.literal 233 [13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 125, 126, 127, 130, 132, 133, 134, 135, 137, 139, 140, 143, 144, 147, 150, 154, 155, 163, 164, 165, 169, 170, 174, 181, 185, 186, 187, 188, 189, 195, 198, 201, 202, 206, 208, 209, 211, 216, 217, 219, 220, 223, 225, 227, 228, 231, 232]
def split : Second.Split 13 := ⟨7,10,10,3,1,3,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-6,-17),.south⟩
def schedule := 0xe00000000100200000000100000100000100200000000100000000100200300400000100000000100000100200300000000100200000100200000100200300400500000000000000000100200300000100200300400500600000100200300000000100200300000000000100200300400500600700000000100200300000100200000100200000000100200000000100000100000000000000100000100200000000000000100200000100000100200000000000100000100000000100000000100000100000000000000100200300400000000100200000000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 234 schedule :=
  Lift.checked (k:=233) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 125, 126, 127, 130, 132, 133, 134, 135, 137, 139, 140, 143, 144, 147, 150, 154, 155, 163, 164, 165, 169, 170, 174, 181, 185, 186, 187, 188, 189, 195, 198, 201, 202, 206, 208, 209, 211, 216, 217, 219, 220, 223, 225, 227, 228, 231, 232]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=233) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 125, 126, 127, 130, 132, 133, 134, 135, 137, 139, 140, 143, 144, 147, 150, 154, 155, 163, 164, 165, 169, 170, 174, 181, 185, 186, 187, 188, 189, 195, 198, 201, 202, 206, 208, 209, 211, 216, 217, 219, 220, 223, 225, 227, 228, 231, 232]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 234 schedule 15709 (start 22) gridRef15x521 := runRef15x521

theorem grid : Lift.gate 234 15 22 frame split 100035
    (Carrier.stop 234 schedule gridRef15x521) = true := by decide +kernel

theorem entered : Lift.Entry rule 100035 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-18,-20,45,42⟩ 233 22 100035
    (Carrier.stop 234 schedule gridRef15x521) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 100035 ≤ 233 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 100035 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 232 [13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 125, 126, 127, 130, 132, 133, 134, 135, 137, 139, 140, 143, 144, 147, 150, 154, 155, 163, 164, 165, 169, 170, 174, 181, 185, 186, 187, 188, 189, 195, 198, 201, 202, 206, 208, 209, 211, 216, 217, 219, 220, 223, 225, 227, 228, 231, 232]

theorem transferred : RawEntry witness split 100035 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 100035 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 100035 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=100035) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (100035+i)) 1132 (-2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=100035) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 233 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 100035 frame ∧
      Highway (fun i => orbit v (100035+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=233) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x521
