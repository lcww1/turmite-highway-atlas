import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x658 218 0xe00000000000000100200300400500000100000000100000100200000000100000100200300400000100200000000100200000100000000000000100200300000000100000000100000100200000000000100200300400500000000100200300400500600700800900a00b00000000100000000000000100000000000000100000100200300000100000100000100000100000100000000000100000100000000100000000100000100000000100000100200000000000000000100000100200300000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 34 "" 16384 18239
#last_grid gridRef15x658 runRef15x658

namespace Ref15x658
def rule := Lift.literal 217 [13, 28, 43, 58, 73, 87, 88, 92, 94, 95, 96, 97, 98, 101, 103, 104, 106, 108, 109, 111, 112, 114, 116, 117, 118, 120, 122, 124, 126, 128, 132, 134, 135, 136, 137, 139, 140, 141, 142, 144, 145, 157, 158, 164, 165, 166, 169, 171, 172, 174, 175, 179, 180, 181, 182, 184, 187, 188, 191, 196, 198, 199, 202, 204, 205, 207, 213, 214, 215, 216]
def split : Second.Split 13 := ⟨7,0,13,3,11,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-22,-17),.south⟩
def schedule := 0xe00000000000000100200300400500000100000000100000100200000000100000100200300400000100200000000100200000100000000000000100200300000000100000000100000100200000000000100200300400500000000100200300400500600700800900a00b00000000100000000000000100000000000000100000100200300000100000100000100000100000100000000000100000100000000100000000100000100000000100000100200000000000000000100000100200300000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 218 schedule :=
  Lift.checked (k:=217) (rs:=[13, 28, 43, 58, 73, 87, 88, 92, 94, 95, 96, 97, 98, 101, 103, 104, 106, 108, 109, 111, 112, 114, 116, 117, 118, 120, 122, 124, 126, 128, 132, 134, 135, 136, 137, 139, 140, 141, 142, 144, 145, 157, 158, 164, 165, 166, 169, 171, 172, 174, 175, 179, 180, 181, 182, 184, 187, 188, 191, 196, 198, 199, 202, 204, 205, 207, 213, 214, 215, 216]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=217) (rs:=[13, 28, 43, 58, 73, 87, 88, 92, 94, 95, 96, 97, 98, 101, 103, 104, 106, 108, 109, 111, 112, 114, 116, 117, 118, 120, 122, 124, 126, 128, 132, 134, 135, 136, 137, 139, 140, 141, 142, 144, 145, 157, 158, 164, 165, 166, 169, 171, 172, 174, 175, 179, 180, 181, 182, 184, 187, 188, 191, 196, 198, 199, 202, 204, 205, 207, 213, 214, 215, 216]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 218 schedule 18239 (start 34) gridRef15x658 := runRef15x658

theorem grid : Lift.gate 218 17 34 frame split 115087
    (Carrier.stop 218 schedule gridRef15x658) = true := by decide +kernel

theorem entered : Lift.Entry rule 115087 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-30,-22,49,47⟩ 217 34 115087
    (Carrier.stop 218 schedule gridRef15x658) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 115087 ≤ 217 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 115087 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 216 [13, 28, 43, 58, 73, 87, 88, 92, 94, 95, 96, 97, 98, 101, 103, 104, 106, 108, 109, 111, 112, 114, 116, 117, 118, 120, 122, 124, 126, 128, 132, 134, 135, 136, 137, 139, 140, 141, 142, 144, 145, 157, 158, 164, 165, 166, 169, 171, 172, 174, 175, 179, 180, 181, 182, 184, 187, 188, 191, 196, 198, 199, 202, 204, 205, 207, 213, 214, 215, 216]

theorem transferred : RawEntry witness split 115087 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 115087 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 115087 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=115087) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (115087+i)) 1132 (-2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=115087) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 217 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 115087 frame ∧
      Highway (fun i => orbit v (115087+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=217) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x658
