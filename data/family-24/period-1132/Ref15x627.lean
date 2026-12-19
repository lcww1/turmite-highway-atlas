import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x627 239 0xe00f01001101201300000000100000100200000100200000100200000000100200300400000000000100000100000100000100000000100200300000100200300000100000100200000000000100000100000000100200300000100200000000000000100000000100200300000000100000100200300000100000000000000000100200300400500000000100200300400500000100200000000000100000000000100000100200000000000100200300400000000000000100200300400500000000100000000100000000000000000000000000000100000100200300000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 24 "" 16384 13459
#last_grid gridRef15x627 runRef15x627

namespace Ref15x627
def rule := Lift.literal 238 [13, 28, 43, 58, 73, 89, 90, 94, 96, 97, 98, 99, 100, 101, 102, 103, 104, 106, 107, 109, 110, 116, 117, 118, 119, 124, 125, 126, 129, 131, 132, 133, 135, 136, 137, 140, 146, 147, 153, 154, 155, 156, 157, 159, 163, 165, 166, 170, 171, 173, 174, 175, 176, 179, 183, 184, 186, 188, 189, 190, 193, 195, 199, 203, 204, 206, 208, 210, 212, 213, 214, 219, 220, 223, 226, 229, 231, 232]
def split : Second.Split 13 := ⟨7,3,2,3,8,11,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-9,23),.west⟩
def schedule := 0xe00f01001101201300000000100000100200000100200000100200000000100200300400000000000100000100000100000100000000100200300000100200300000100000100200000000000100000100000000100200300000100200000000000000100000000100200300000000100000100200300000100000000000000000100200300400500000000100200300400500000100200000000000100000000000100000100200000000000100200300400000000000000100200300400500000000100000000100000000000000000000000000000100000100200300000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 239 schedule :=
  Lift.checked (k:=238) (rs:=[13, 28, 43, 58, 73, 89, 90, 94, 96, 97, 98, 99, 100, 101, 102, 103, 104, 106, 107, 109, 110, 116, 117, 118, 119, 124, 125, 126, 129, 131, 132, 133, 135, 136, 137, 140, 146, 147, 153, 154, 155, 156, 157, 159, 163, 165, 166, 170, 171, 173, 174, 175, 176, 179, 183, 184, 186, 188, 189, 190, 193, 195, 199, 203, 204, 206, 208, 210, 212, 213, 214, 219, 220, 223, 226, 229, 231, 232]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=238) (rs:=[13, 28, 43, 58, 73, 89, 90, 94, 96, 97, 98, 99, 100, 101, 102, 103, 104, 106, 107, 109, 110, 116, 117, 118, 119, 124, 125, 126, 129, 131, 132, 133, 135, 136, 137, 140, 146, 147, 153, 154, 155, 156, 157, 159, 163, 165, 166, 170, 171, 173, 174, 175, 176, 179, 183, 184, 186, 188, 189, 190, 193, 195, 199, 203, 204, 206, 208, 210, 212, 213, 214, 219, 220, 223, 226, 229, 231, 232]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 239 schedule 13459 (start 24) gridRef15x627 := runRef15x627

theorem grid : Lift.gate 239 15 24 frame split 106054
    (Carrier.stop 239 schedule gridRef15x627) = true := by decide +kernel

theorem entered : Lift.Entry rule 106054 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-20,-25,44,52⟩ 238 24 106054
    (Carrier.stop 239 schedule gridRef15x627) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 106054 ≤ 238 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 106054 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 232 [13, 28, 43, 58, 73, 89, 90, 94, 96, 97, 98, 99, 100, 101, 102, 103, 104, 106, 107, 109, 110, 116, 117, 118, 119, 124, 125, 126, 129, 131, 132, 133, 135, 136, 137, 140, 146, 147, 153, 154, 155, 156, 157, 159, 163, 165, 166, 170, 171, 173, 174, 175, 176, 179, 183, 184, 186, 188, 189, 190, 193, 195, 199, 203, 204, 206, 208, 210, 212, 213, 214, 219, 220, 223, 226, 229, 231, 232]

theorem transferred : RawEntry witness split 106054 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 106054 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 106054 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=106054) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (106054+i)) 1132 (-2,2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=106054) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 238 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 106054 frame ∧
      Highway (fun i => orbit v (106054+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=238) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x627
