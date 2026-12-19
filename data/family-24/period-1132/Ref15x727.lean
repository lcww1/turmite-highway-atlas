import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x727 200 0xe00f00000100200300000100200000100200300400000000000100200300000000100000000000100200000100000100200000000100000100200300000100200300000000000100200300400000000000100200300400000100000000100000000100000100200300000100000000000000000100000000100000000100000100200300400500600000100000100200300400500000100000100200300400000100200300000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 14 "" 16384 5199
#last_grid gridRef15x727 runRef15x727

namespace Ref15x727
def rule := Lift.literal 199 [13, 28, 43, 58, 73, 87, 88, 89, 93, 98, 100, 106, 108, 115, 117, 118, 120, 121, 123, 124, 125, 126, 127, 129, 133, 135, 136, 138, 139, 141, 146, 147, 148, 153, 154, 155, 159, 163, 165, 166, 169, 171, 174, 175, 176, 178, 179, 183, 184, 185, 190, 193, 197]
def split : Second.Split 13 := ⟨4,3,13,6,8,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(0,-17),.south⟩
def schedule := 0xe00f00000100200300000100200000100200300400000000000100200300000000100000000000100200000100000100200000000100000100200300000100200300000000000100200300400000000000100200300400000100000000100000000100000100200300000100000000000000000100000000100000000100000100200300400500600000100000100200300400500000100000100200300400000100200300000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 200 schedule :=
  Lift.checked (k:=199) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 93, 98, 100, 106, 108, 115, 117, 118, 120, 121, 123, 124, 125, 126, 127, 129, 133, 135, 136, 138, 139, 141, 146, 147, 148, 153, 154, 155, 159, 163, 165, 166, 169, 171, 174, 175, 176, 178, 179, 183, 184, 185, 190, 193, 197]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=199) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 93, 98, 100, 106, 108, 115, 117, 118, 120, 121, 123, 124, 125, 126, 127, 129, 133, 135, 136, 138, 139, 141, 146, 147, 148, 153, 154, 155, 159, 163, 165, 166, 169, 171, 174, 175, 176, 178, 179, 183, 184, 185, 190, 193, 197]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 200 schedule 5199 (start 14) gridRef15x727 := runRef15x727

theorem grid : Lift.gate 200 13 14 frame split 52235
    (Carrier.stop 200 schedule gridRef15x727) = true := by decide +kernel

theorem entered : Lift.Entry rule 52235 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-10,-18,37,37⟩ 199 14 52235
    (Carrier.stop 200 schedule gridRef15x727) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 52235 ≤ 199 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 52235 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 197 [13, 28, 43, 58, 73, 87, 88, 89, 93, 98, 100, 106, 108, 115, 117, 118, 120, 121, 123, 124, 125, 126, 127, 129, 133, 135, 136, 138, 139, 141, 146, 147, 148, 153, 154, 155, 159, 163, 165, 166, 169, 171, 174, 175, 176, 178, 179, 183, 184, 185, 190, 193, 197]

theorem transferred : RawEntry witness split 52235 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 52235 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 52235 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=52235) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (52235+i)) 1132 (-2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=52235) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 199 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 52235 frame ∧
      Highway (fun i => orbit v (52235+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=199) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x727
