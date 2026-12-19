import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x544 186 0xe00f01000000000100000000100000100200300000000100200300000100000100000000000100200000000100000100200000000100200300400500600000100000000100000100000000000000000100000100000100200300000000100000100000000100000100000100200300400500600000100000100200300400500000100000100200300400000100200300000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 11 "" 16384 3608
#last_grid gridRef15x544 runRef15x544

namespace Ref15x544
def rule := Lift.literal 185 [13, 28, 43, 58, 73, 87, 88, 89, 93, 98, 100, 106, 108, 115, 117, 119, 120, 122, 124, 125, 129, 131, 133, 134, 135, 136, 137, 139, 141, 142, 144, 151, 152, 155, 157, 158, 161, 162, 163, 165, 167, 171, 172, 176, 178, 179, 181, 182]
def split : Second.Split 13 := ⟨7,9,1,3,2,12,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-3,-20),.south⟩
def schedule := 0xe00f01000000000100000000100000100200300000000100200300000100000100000000000100200000000100000100200000000100200300400500600000100000000100000100000000000000000100000100000100200300000000100000100000000100000100000100200300400500600000100000100200300400500000100000100200300400000100200300000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 186 schedule :=
  Lift.checked (k:=185) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 93, 98, 100, 106, 108, 115, 117, 119, 120, 122, 124, 125, 129, 131, 133, 134, 135, 136, 137, 139, 141, 142, 144, 151, 152, 155, 157, 158, 161, 162, 163, 165, 167, 171, 172, 176, 178, 179, 181, 182]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=185) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 93, 98, 100, 106, 108, 115, 117, 119, 120, 122, 124, 125, 129, 131, 133, 134, 135, 136, 137, 139, 141, 142, 144, 151, 152, 155, 157, 158, 161, 162, 163, 165, 167, 171, 172, 176, 178, 179, 181, 182]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 186 schedule 3608 (start 11) gridRef15x544 := runRef15x544

theorem grid : Lift.gate 186 13 11 frame split 37113
    (Carrier.stop 186 schedule gridRef15x544) = true := by decide +kernel

theorem entered : Lift.Entry rule 37113 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-7,-21,29,33⟩ 185 11 37113
    (Carrier.stop 186 schedule gridRef15x544) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 37113 ≤ 185 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 37113 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 182 [13, 28, 43, 58, 73, 87, 88, 89, 93, 98, 100, 106, 108, 115, 117, 119, 120, 122, 124, 125, 129, 131, 133, 134, 135, 136, 137, 139, 141, 142, 144, 151, 152, 155, 157, 158, 161, 162, 163, 165, 167, 171, 172, 176, 178, 179, 181, 182]

theorem transferred : RawEntry witness split 37113 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 37113 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 37113 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=37113) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (37113+i)) 1132 (-2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=37113) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 185 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 37113 frame ∧
      Highway (fun i => orbit v (37113+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=185) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x544
