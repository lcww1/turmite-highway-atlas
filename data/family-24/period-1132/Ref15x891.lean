import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x891 237 0xe00f01000000000100200000100200000000100200300400000100000000100000100000100200300000000000100200300000100000000100200000100000000000100000100200300000100000100000100200300400500000000000100200300400500000100000000000000100000000100000000000000000100000100000100200300000100200000000100200000000100000100000000000000100000100200000000000000100200000100000100200000000000100000100000000100000000100000100000000000000100200300400000000100200000000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 21 "" 16384 20427
#last_grid gridRef15x891 runRef15x891

namespace Ref15x891
def rule := Lift.literal 236 [13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 125, 126, 127, 130, 132, 133, 134, 135, 137, 139, 140, 143, 144, 147, 151, 153, 155, 156, 157, 158, 159, 161, 162, 164, 165, 166, 167, 169, 175, 176, 177, 183, 185, 187, 191, 193, 194, 195, 197, 200, 201, 203, 207, 208, 209, 213, 215, 217, 218, 220, 225, 226, 229, 232, 233]
def split : Second.Split 13 := ⟨5,8,4,5,3,9,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-10,-21),.south⟩
def schedule := 0xe00f01000000000100200000100200000000100200300400000100000000100000100000100200300000000000100200300000100000000100200000100000000000100000100200300000100000100000100200300400500000000000100200300400500000100000000000000100000000100000000000000000100000100000100200300000100200000000100200000000100000100000000000000100000100200000000000000100200000100000100200000000000100000100000000100000000100000100000000000000100200300400000000100200000000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 237 schedule :=
  Lift.checked (k:=236) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 125, 126, 127, 130, 132, 133, 134, 135, 137, 139, 140, 143, 144, 147, 151, 153, 155, 156, 157, 158, 159, 161, 162, 164, 165, 166, 167, 169, 175, 176, 177, 183, 185, 187, 191, 193, 194, 195, 197, 200, 201, 203, 207, 208, 209, 213, 215, 217, 218, 220, 225, 226, 229, 232, 233]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=236) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 125, 126, 127, 130, 132, 133, 134, 135, 137, 139, 140, 143, 144, 147, 151, 153, 155, 156, 157, 158, 159, 161, 162, 164, 165, 166, 167, 169, 175, 176, 177, 183, 185, 187, 191, 193, 194, 195, 197, 200, 201, 203, 207, 208, 209, 213, 215, 217, 218, 220, 225, 226, 229, 232, 233]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 237 schedule 20427 (start 21) gridRef15x891 := runRef15x891

theorem grid : Lift.gate 237 13 21 frame split 116863
    (Carrier.stop 237 schedule gridRef15x891) = true := by decide +kernel

theorem entered : Lift.Entry rule 116863 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-17,-22,43,53⟩ 236 21 116863
    (Carrier.stop 237 schedule gridRef15x891) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 116863 ≤ 236 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 116863 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 233 [13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 125, 126, 127, 130, 132, 133, 134, 135, 137, 139, 140, 143, 144, 147, 151, 153, 155, 156, 157, 158, 159, 161, 162, 164, 165, 166, 167, 169, 175, 176, 177, 183, 185, 187, 191, 193, 194, 195, 197, 200, 201, 203, 207, 208, 209, 213, 215, 217, 218, 220, 225, 226, 229, 232, 233]

theorem transferred : RawEntry witness split 116863 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 116863 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 116863 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=116863) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (116863+i)) 1132 (-2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=116863) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 236 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 116863 frame ∧
      Highway (fun i => orbit v (116863+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=236) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x891
