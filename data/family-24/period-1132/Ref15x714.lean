import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x714 199 0xe00000100200000000000100000100000100000000100200300400500600000100000100200300400000000100200300400000000000000100000000100000100000000000100200300400000000100000000000000100000100000100000000100200300000000000100000000100000000100000000100000000100000100200300400500600000100000100200300400500000100000100200300400000100200300000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 17 "" 16384 4759
#last_grid gridRef15x714 runRef15x714

namespace Ref15x714
def rule := Lift.literal 198 [13, 28, 43, 58, 73, 87, 88, 89, 93, 98, 100, 106, 108, 115, 117, 118, 120, 121, 123, 124, 126, 127, 129, 130, 131, 135, 136, 138, 140, 142, 143, 144, 145, 147, 148, 153, 154, 155, 157, 159, 160, 162, 163, 164, 165, 170, 171, 176, 178, 185, 186, 188, 190, 192, 193, 194, 197]
def split : Second.Split 13 := ⟨6,8,13,4,3,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(0,-17),.south⟩
def schedule := 0xe00000100200000000000100000100000100000000100200300400500600000100000100200300400000000100200300400000000000000100000000100000100000000000100200300400000000100000000000000100000100000100000000100200300000000000100000000100000000100000000100000000100000100200300400500600000100000100200300400500000100000100200300400000100200300000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 199 schedule :=
  Lift.checked (k:=198) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 93, 98, 100, 106, 108, 115, 117, 118, 120, 121, 123, 124, 126, 127, 129, 130, 131, 135, 136, 138, 140, 142, 143, 144, 145, 147, 148, 153, 154, 155, 157, 159, 160, 162, 163, 164, 165, 170, 171, 176, 178, 185, 186, 188, 190, 192, 193, 194, 197]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=198) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 93, 98, 100, 106, 108, 115, 117, 118, 120, 121, 123, 124, 126, 127, 129, 130, 131, 135, 136, 138, 140, 142, 143, 144, 145, 147, 148, 153, 154, 155, 157, 159, 160, 162, 163, 164, 165, 170, 171, 176, 178, 185, 186, 188, 190, 192, 193, 194, 197]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 199 schedule 4759 (start 17) gridRef15x714 := runRef15x714

theorem grid : Lift.gate 199 16 17 frame split 44863
    (Carrier.stop 199 schedule gridRef15x714) = true := by decide +kernel

theorem entered : Lift.Entry rule 44863 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-13,-21,35,36⟩ 198 17 44863
    (Carrier.stop 199 schedule gridRef15x714) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 44863 ≤ 198 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 44863 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 197 [13, 28, 43, 58, 73, 87, 88, 89, 93, 98, 100, 106, 108, 115, 117, 118, 120, 121, 123, 124, 126, 127, 129, 130, 131, 135, 136, 138, 140, 142, 143, 144, 145, 147, 148, 153, 154, 155, 157, 159, 160, 162, 163, 164, 165, 170, 171, 176, 178, 185, 186, 188, 190, 192, 193, 194, 197]

theorem transferred : RawEntry witness split 44863 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 44863 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 44863 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=44863) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (44863+i)) 1132 (-2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=44863) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 198 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 44863 frame ∧
      Highway (fun i => orbit v (44863+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=198) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x714
