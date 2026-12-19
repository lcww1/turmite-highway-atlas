import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x676 218 0xe00000000100200000000100200000000000000000000000100200300000100200300000100200300400000000000000100000000100000000000000100000100200300000000000000100000000000000100000000000000100000100200000100000100000100200000100200000000100200000000100000100000000000000100000100200000000000000100200000100000100200000000000100000100000000100000000100000100000000000000100200300400000000100200000000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 16 "" 16384 15161
#last_grid gridRef15x676 runRef15x676

namespace Ref15x676
def rule := Lift.literal 217 [13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 125, 126, 127, 130, 132, 133, 134, 135, 137, 139, 140, 143, 144, 147, 150, 152, 154, 157, 159, 160, 161, 162, 164, 165, 166, 167, 169, 170, 171, 172, 176, 178, 179, 180, 181, 183, 184, 186, 187, 188, 189, 194, 198, 202, 203, 204, 205, 206, 207, 208, 211, 212, 215, 216]
def split : Second.Split 13 := ⟨4,0,4,6,11,9,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-6,-17),.south⟩
def schedule := 0xe00000000100200000000100200000000000000000000000100200300000100200300000100200300400000000000000100000000100000000000000100000100200300000000000000100000000000000100000000000000100000100200000100000100000100200000100200000000100200000000100000100000000000000100000100200000000000000100200000100000100200000000000100000100000000100000000100000100000000000000100200300400000000100200000000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 218 schedule :=
  Lift.checked (k:=217) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 125, 126, 127, 130, 132, 133, 134, 135, 137, 139, 140, 143, 144, 147, 150, 152, 154, 157, 159, 160, 161, 162, 164, 165, 166, 167, 169, 170, 171, 172, 176, 178, 179, 180, 181, 183, 184, 186, 187, 188, 189, 194, 198, 202, 203, 204, 205, 206, 207, 208, 211, 212, 215, 216]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=217) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 125, 126, 127, 130, 132, 133, 134, 135, 137, 139, 140, 143, 144, 147, 150, 152, 154, 157, 159, 160, 161, 162, 164, 165, 166, 167, 169, 170, 171, 172, 176, 178, 179, 180, 181, 183, 184, 186, 187, 188, 189, 194, 198, 202, 203, 204, 205, 206, 207, 208, 211, 212, 215, 216]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 218 schedule 15161 (start 16) gridRef15x676 := runRef15x676

theorem grid : Lift.gate 218 15 16 frame split 87295
    (Carrier.stop 218 schedule gridRef15x676) = true := by decide +kernel

theorem entered : Lift.Entry rule 87295 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-12,-20,38,41⟩ 217 16 87295
    (Carrier.stop 218 schedule gridRef15x676) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 87295 ≤ 217 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 87295 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 216 [13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 125, 126, 127, 130, 132, 133, 134, 135, 137, 139, 140, 143, 144, 147, 150, 152, 154, 157, 159, 160, 161, 162, 164, 165, 166, 167, 169, 170, 171, 172, 176, 178, 179, 180, 181, 183, 184, 186, 187, 188, 189, 194, 198, 202, 203, 204, 205, 206, 207, 208, 211, 212, 215, 216]

theorem transferred : RawEntry witness split 87295 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 87295 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 87295 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=87295) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (87295+i)) 1132 (-2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=87295) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 217 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 87295 frame ∧
      Highway (fun i => orbit v (87295+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=217) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x676
