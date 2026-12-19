import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x653 178 0xe00f01001100000000100200000100000100000000000000000000000000100000100200000100200300400500000100200000000100200000000100000100000000000000100000100200000000000000100200000100000100200000000000100000100000000100000000100000100000000000000100200300400000000100200000000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 15 "" 16384 4070
#last_grid gridRef15x653 runRef15x653

namespace Ref15x653
def rule := Lift.literal 177 [13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 125, 126, 127, 130, 132, 133, 134, 135, 137, 139, 140, 143, 144, 147, 153, 156, 158, 159, 160, 161, 162, 163, 164, 165, 167, 169, 172, 173]
def split : Second.Split 13 := ⟨3,10,9,7,1,4,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-5,-16),.south⟩
def schedule := 0xe00f01001100000000100200000100000100000000000000000000000000100000100200000100200300400500000100200000000100200000000100000100000000000000100000100200000000000000100200000100000100200000000000100000100000000100000000100000100000000000000100200300400000000100200000000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 178 schedule :=
  Lift.checked (k:=177) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 125, 126, 127, 130, 132, 133, 134, 135, 137, 139, 140, 143, 144, 147, 153, 156, 158, 159, 160, 161, 162, 163, 164, 165, 167, 169, 172, 173]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=177) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 125, 126, 127, 130, 132, 133, 134, 135, 137, 139, 140, 143, 144, 147, 153, 156, 158, 159, 160, 161, 162, 163, 164, 165, 167, 169, 172, 173]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 178 schedule 4070 (start 15) gridRef15x653 := runRef15x653

theorem grid : Lift.gate 178 13 15 frame split 33449
    (Carrier.stop 178 schedule gridRef15x653) = true := by decide +kernel

theorem entered : Lift.Entry rule 33449 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-11,-17,27,31⟩ 177 15 33449
    (Carrier.stop 178 schedule gridRef15x653) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 33449 ≤ 177 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 33449 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 173 [13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 125, 126, 127, 130, 132, 133, 134, 135, 137, 139, 140, 143, 144, 147, 153, 156, 158, 159, 160, 161, 162, 163, 164, 165, 167, 169, 172, 173]

theorem transferred : RawEntry witness split 33449 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 33449 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 33449 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=33449) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (33449+i)) 1132 (-2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=33449) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 177 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 33449 frame ∧
      Highway (fun i => orbit v (33449+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=177) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x653
