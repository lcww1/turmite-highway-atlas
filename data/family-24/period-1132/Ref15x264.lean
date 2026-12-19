import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x264 250 0xe00f00000100000100000000100200000100000000100200000100000000100200300400500600700000000000000000100000000100000100000100000100200000000000100000000000100200300400000100200300000000000100000100000000100200300000000100200300400000000100200300400500600700800000100200300400500600000100200300000100000000100000000100000000100000100000000100000100000000100200300000000100200000100200000000000100200300400000100000000000100000100200300000100200300000000100200000100200300000000100200300400000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 24 "" 16384 20491
#last_grid gridRef15x264 runRef15x264

namespace Ref15x264
def rule := Lift.literal 249 [13, 28, 43, 58, 73, 87, 88, 93, 94, 98, 101, 102, 106, 110, 112, 113, 114, 116, 121, 122, 123, 126, 129, 130, 134, 135, 137, 139, 140, 142, 144, 145, 147, 148, 150, 151, 153, 157, 164, 173, 174, 179, 180, 184, 185, 187, 189, 190, 191, 195, 200, 201, 202, 204, 205, 206, 209, 211, 213, 215, 216, 218, 219, 220, 221, 222, 230, 231, 233, 236, 237, 239, 242, 243, 245, 247]
def split : Second.Split 13 := ⟨1,6,12,9,5,1,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-8,-13),.south⟩
def schedule := 0xe00f00000100000100000000100200000100000000100200000100000000100200300400500600700000000000000000100000000100000100000100000100200000000000100000000000100200300400000100200300000000000100000100000000100200300000000100200300400000000100200300400500600700800000100200300400500600000100200300000100000000100000000100000000100000100000000100000100000000100200300000000100200000100200000000000100200300400000100000000000100000100200300000100200300000000100200000100200300000000100200300400000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 250 schedule :=
  Lift.checked (k:=249) (rs:=[13, 28, 43, 58, 73, 87, 88, 93, 94, 98, 101, 102, 106, 110, 112, 113, 114, 116, 121, 122, 123, 126, 129, 130, 134, 135, 137, 139, 140, 142, 144, 145, 147, 148, 150, 151, 153, 157, 164, 173, 174, 179, 180, 184, 185, 187, 189, 190, 191, 195, 200, 201, 202, 204, 205, 206, 209, 211, 213, 215, 216, 218, 219, 220, 221, 222, 230, 231, 233, 236, 237, 239, 242, 243, 245, 247]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=249) (rs:=[13, 28, 43, 58, 73, 87, 88, 93, 94, 98, 101, 102, 106, 110, 112, 113, 114, 116, 121, 122, 123, 126, 129, 130, 134, 135, 137, 139, 140, 142, 144, 145, 147, 148, 150, 151, 153, 157, 164, 173, 174, 179, 180, 184, 185, 187, 189, 190, 191, 195, 200, 201, 202, 204, 205, 206, 209, 211, 213, 215, 216, 218, 219, 220, 221, 222, 230, 231, 233, 236, 237, 239, 242, 243, 245, 247]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 250 schedule 20491 (start 24) gridRef15x264 := runRef15x264

theorem grid : Lift.gate 250 13 24 frame split 143691
    (Carrier.stop 250 schedule gridRef15x264) = true := by decide +kernel

theorem entered : Lift.Entry rule 143691 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-20,-14,61,42⟩ 249 24 143691
    (Carrier.stop 250 schedule gridRef15x264) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 143691 ≤ 249 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 143691 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 247 [13, 28, 43, 58, 73, 87, 88, 93, 94, 98, 101, 102, 106, 110, 112, 113, 114, 116, 121, 122, 123, 126, 129, 130, 134, 135, 137, 139, 140, 142, 144, 145, 147, 148, 150, 151, 153, 157, 164, 173, 174, 179, 180, 184, 185, 187, 189, 190, 191, 195, 200, 201, 202, 204, 205, 206, 209, 211, 213, 215, 216, 218, 219, 220, 221, 222, 230, 231, 233, 236, 237, 239, 242, 243, 245, 247]

theorem transferred : RawEntry witness split 143691 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 143691 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 143691 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=143691) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (143691+i)) 1132 (-2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=143691) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 249 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 143691 frame ∧
      Highway (fun i => orbit v (143691+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=249) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x264
