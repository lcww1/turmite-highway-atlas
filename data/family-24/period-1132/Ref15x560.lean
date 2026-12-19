import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x560 191 0xe00f00000100200000100200000000100000100000100000000000100200300000100000100000000100000000100200300400000000000100200300000000000100000000000100000000000100200300000100200000000000000000100000000000000000100000000100000000100000100200300400500600000100000100200300400500000100000100200300400000100200300000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 13 "" 16384 4967
#last_grid gridRef15x560 runRef15x560

namespace Ref15x560
def rule := Lift.literal 190 [13, 28, 43, 58, 73, 87, 88, 89, 93, 98, 100, 106, 108, 115, 117, 118, 120, 121, 123, 124, 125, 126, 127, 129, 130, 131, 132, 133, 136, 140, 141, 142, 144, 145, 146, 148, 149, 150, 154, 155, 156, 161, 162, 164, 165, 167, 169, 173, 174, 175, 177, 179, 181, 182, 185, 188]
def split : Second.Split 13 := ⟨7,7,13,3,4,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(0,-17),.south⟩
def schedule := 0xe00f00000100200000100200000000100000100000100000000000100200300000100000100000000100000000100200300400000000000100200300000000000100000000000100000000000100200300000100200000000000000000100000000000000000100000000100000000100000100200300400500600000100000100200300400500000100000100200300400000100200300000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 191 schedule :=
  Lift.checked (k:=190) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 93, 98, 100, 106, 108, 115, 117, 118, 120, 121, 123, 124, 125, 126, 127, 129, 130, 131, 132, 133, 136, 140, 141, 142, 144, 145, 146, 148, 149, 150, 154, 155, 156, 161, 162, 164, 165, 167, 169, 173, 174, 175, 177, 179, 181, 182, 185, 188]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=190) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 93, 98, 100, 106, 108, 115, 117, 118, 120, 121, 123, 124, 125, 126, 127, 129, 130, 131, 132, 133, 136, 140, 141, 142, 144, 145, 146, 148, 149, 150, 154, 155, 156, 161, 162, 164, 165, 167, 169, 173, 174, 175, 177, 179, 181, 182, 185, 188]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 191 schedule 4967 (start 13) gridRef15x560 := runRef15x560

theorem grid : Lift.gate 191 13 13 frame split 49259
    (Carrier.stop 191 schedule gridRef15x560) = true := by decide +kernel

theorem entered : Lift.Entry rule 49259 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-9,-18,29,42⟩ 190 13 49259
    (Carrier.stop 191 schedule gridRef15x560) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 49259 ≤ 190 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 49259 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 188 [13, 28, 43, 58, 73, 87, 88, 89, 93, 98, 100, 106, 108, 115, 117, 118, 120, 121, 123, 124, 125, 126, 127, 129, 130, 131, 132, 133, 136, 140, 141, 142, 144, 145, 146, 148, 149, 150, 154, 155, 156, 161, 162, 164, 165, 167, 169, 173, 174, 175, 177, 179, 181, 182, 185, 188]

theorem transferred : RawEntry witness split 49259 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 49259 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 49259 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=49259) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (49259+i)) 1132 (-2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=49259) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 190 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 49259 frame ∧
      Highway (fun i => orbit v (49259+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=190) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x560
