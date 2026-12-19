import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x527 217 0xe00f00000000100000100000000100200000000000100000000000100000000000000100000000100000000000000000100000100200000000100000100200300000000000100000000100000000000100000100000000000000100000100000100200300000000100200000000100000100200300000000100200000000100200300000000000100000100000000000000100200300000000100200300000000100200000000100200300400500000000000100200300000000000000000000100000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 22 "" 16384 20354
#last_grid gridRef15x527 runRef15x527

namespace Ref15x527
def rule := Lift.literal 216 [13, 28, 43, 58, 73, 87, 89, 90, 91, 92, 93, 94, 98, 99, 100, 106, 107, 110, 111, 115, 116, 120, 121, 122, 123, 125, 127, 128, 129, 133, 134, 137, 138, 142, 144, 145, 148, 149, 153, 155, 157, 158, 159, 160, 162, 164, 165, 166, 168, 169, 171, 172, 173, 177, 179, 180, 183, 185, 186, 187, 188, 189, 191, 192, 194, 195, 196, 197, 199, 200, 201, 203, 204, 205, 208, 209, 211, 213, 214]
def split : Second.Split 13 := ⟨3,1,9,7,10,4,rfl,rfl,rfl⟩
def frame : Frame := ⟨(25,-23),.east⟩
def schedule := 0xe00f00000000100000100000000100200000000000100000000000100000000000000100000000100000000000000000100000100200000000100000100200300000000000100000000100000000000100000100000000000000100000100000100200300000000100200000000100000100200300000000100200000000100200300000000000100000100000000000000100200300000000100200300000000100200000000100200300400500000000000100200300000000000000000000100000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 217 schedule :=
  Lift.checked (k:=216) (rs:=[13, 28, 43, 58, 73, 87, 89, 90, 91, 92, 93, 94, 98, 99, 100, 106, 107, 110, 111, 115, 116, 120, 121, 122, 123, 125, 127, 128, 129, 133, 134, 137, 138, 142, 144, 145, 148, 149, 153, 155, 157, 158, 159, 160, 162, 164, 165, 166, 168, 169, 171, 172, 173, 177, 179, 180, 183, 185, 186, 187, 188, 189, 191, 192, 194, 195, 196, 197, 199, 200, 201, 203, 204, 205, 208, 209, 211, 213, 214]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=216) (rs:=[13, 28, 43, 58, 73, 87, 89, 90, 91, 92, 93, 94, 98, 99, 100, 106, 107, 110, 111, 115, 116, 120, 121, 122, 123, 125, 127, 128, 129, 133, 134, 137, 138, 142, 144, 145, 148, 149, 153, 155, 157, 158, 159, 160, 162, 164, 165, 166, 168, 169, 171, 172, 173, 177, 179, 180, 183, 185, 186, 187, 188, 189, 191, 192, 194, 195, 196, 197, 199, 200, 201, 203, 204, 205, 208, 209, 211, 213, 214]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 217 schedule 20354 (start 22) gridRef15x527 := runRef15x527

theorem grid : Lift.gate 217 15 22 frame split 135786
    (Carrier.stop 217 schedule gridRef15x527) = true := by decide +kernel

theorem entered : Lift.Entry rule 135786 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-18,-26,52,52⟩ 216 22 135786
    (Carrier.stop 217 schedule gridRef15x527) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 135786 ≤ 216 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 135786 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 214 [13, 28, 43, 58, 73, 87, 89, 90, 91, 92, 93, 94, 98, 99, 100, 106, 107, 110, 111, 115, 116, 120, 121, 122, 123, 125, 127, 128, 129, 133, 134, 137, 138, 142, 144, 145, 148, 149, 153, 155, 157, 158, 159, 160, 162, 164, 165, 166, 168, 169, 171, 172, 173, 177, 179, 180, 183, 185, 186, 187, 188, 189, 191, 192, 194, 195, 196, 197, 199, 200, 201, 203, 204, 205, 208, 209, 211, 213, 214]

theorem transferred : RawEntry witness split 135786 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 135786 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 135786 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=135786) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (135786+i)) 1132 (2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=135786) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 216 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 135786 frame ∧
      Highway (fun i => orbit v (135786+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=216) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x527
