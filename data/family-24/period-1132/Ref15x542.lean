import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x542 241 0xe00f01001101201301401501601700000100200300400500000100000100200000000000000100000000000000100200300400500600700800000000100200000100200000100200300400500000000000000000100200300000100200300400500600000100200300000000100200300000000000100200300400500600700000000100200300000100200000100200000000100200000000100000100000000000000100000100200000000000000100200000100000100200000000000100000100000000100000000100000100000000000000100200300400000000100200000000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 22 "" 16384 16102
#last_grid gridRef15x542 runRef15x542

namespace Ref15x542
def rule := Lift.literal 240 [13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 125, 126, 127, 130, 132, 133, 134, 135, 137, 139, 140, 143, 144, 147, 150, 154, 155, 163, 164, 165, 169, 170, 174, 181, 185, 186, 187, 188, 189, 195, 198, 201, 202, 211, 212, 213, 214, 216, 217, 218, 219, 222, 224, 230]
def split : Second.Split 13 := ⟨7,9,3,3,2,10,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-9,-20),.south⟩
def schedule := 0xe00f01001101201301401501601700000100200300400500000100000100200000000000000100000000000000100200300400500600700800000000100200000100200000100200300400500000000000000000100200300000100200300400500600000100200300000000100200300000000000100200300400500600700000000100200300000100200000100200000000100200000000100000100000000000000100000100200000000000000100200000100000100200000000000100000100000000100000000100000100000000000000100200300400000000100200000000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 241 schedule :=
  Lift.checked (k:=240) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 125, 126, 127, 130, 132, 133, 134, 135, 137, 139, 140, 143, 144, 147, 150, 154, 155, 163, 164, 165, 169, 170, 174, 181, 185, 186, 187, 188, 189, 195, 198, 201, 202, 211, 212, 213, 214, 216, 217, 218, 219, 222, 224, 230]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=240) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 125, 126, 127, 130, 132, 133, 134, 135, 137, 139, 140, 143, 144, 147, 150, 154, 155, 163, 164, 165, 169, 170, 174, 181, 185, 186, 187, 188, 189, 195, 198, 201, 202, 211, 212, 213, 214, 216, 217, 218, 219, 222, 224, 230]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 241 schedule 16102 (start 22) gridRef15x542 := runRef15x542

theorem grid : Lift.gate 241 13 22 frame split 105117
    (Carrier.stop 241 schedule gridRef15x542) = true := by decide +kernel

theorem entered : Lift.Entry rule 105117 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-18,-21,45,44⟩ 240 22 105117
    (Carrier.stop 241 schedule gridRef15x542) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 105117 ≤ 240 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 105117 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 230 [13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 125, 126, 127, 130, 132, 133, 134, 135, 137, 139, 140, 143, 144, 147, 150, 154, 155, 163, 164, 165, 169, 170, 174, 181, 185, 186, 187, 188, 189, 195, 198, 201, 202, 211, 212, 213, 214, 216, 217, 218, 219, 222, 224, 230]

theorem transferred : RawEntry witness split 105117 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 105117 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 105117 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=105117) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (105117+i)) 1132 (-2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=105117) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 240 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 105117 frame ∧
      Highway (fun i => orbit v (105117+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=240) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x542
