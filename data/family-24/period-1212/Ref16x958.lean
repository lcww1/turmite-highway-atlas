import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef16x958 213 0xf01001101201301401501601701801901a01b00000100200300400500600700800900a00b00c00d00e00000000000000100200300400000100000100200300400000000000100000100000100200000000100200300000000000100200300000100200300400500000000100200000100000000000100200300400500000100000100200000000000000000100200300000000000000000000000000000100200300000100200000100200300000000000000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e 15 "" 16384 4784
#last_grid gridRef16x958 runRef16x958

namespace Ref16x958
def rule := Lift.literal 212 [14, 30, 46, 62, 78, 93, 94, 95, 96, 97, 101, 104, 108, 109, 110, 111, 112, 113, 114, 115, 116, 120, 121, 122, 123, 124, 127, 129, 135, 136, 137, 139, 142, 143, 149, 153, 154, 155, 159, 160, 163, 165, 167, 168, 169, 174, 176, 181, 182, 183, 184, 199]
def split : Second.Split 14 := ⟨7,1,1,4,11,13,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-3,-20),.south⟩
def schedule := 0xf01001101201301401501601701801901a01b00000100200300400500600700800900a00b00c00d00e00000000000000100200300400000100000100200300400000000000100000100000100200000000100200300000000000100200300000100200300400500000000100200000100000000000100200300400500000100000100200000000000000000100200300000000000000000000000000000100200300000100200000100200300000000000000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e

theorem valid : Carrier.Law rule 213 schedule :=
  Lift.checked (k:=212) (rs:=[14, 30, 46, 62, 78, 93, 94, 95, 96, 97, 101, 104, 108, 109, 110, 111, 112, 113, 114, 115, 116, 120, 121, 122, 123, 124, 127, 129, 135, 136, 137, 139, 142, 143, 149, 153, 154, 155, 159, 160, 163, 165, 167, 168, 169, 174, 176, 181, 182, 183, 184, 199]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 14 rule :=
  Lift.compatible (k:=212) (rs:=[14, 30, 46, 62, 78, 93, 94, 95, 96, 97, 101, 104, 108, 109, 110, 111, 112, 113, 114, 115, 116, 120, 121, 122, 123, 124, 127, 129, 135, 136, 137, 139, 142, 143, 149, 153, 154, 155, 159, 160, 163, 165, 167, 168, 169, 174, 176, 181, 182, 183, 184, 199]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 213 schedule 4784 (start 15) gridRef16x958 := runRef16x958

theorem grid : Lift.gate 213 13 15 frame split 44125
    (Carrier.stop 213 schedule gridRef16x958) = true := by decide +kernel

theorem entered : Lift.Entry rule 44125 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-11,-21,32,35⟩ 212 15 44125
    (Carrier.stop 213 schedule gridRef16x958) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 44125 ≤ 212 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 44125 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 184 [14, 30, 46, 62, 78, 93, 94, 95, 96, 97, 101, 104, 108, 109, 110, 111, 112, 113, 114, 115, 116, 120, 121, 122, 123, 124, 127, 129, 135, 136, 137, 139, 142, 143, 149, 153, 154, 155, 159, 160, 163, 165, 167, 168, 169, 174, 176, 181, 182, 183, 184]

theorem transferred : RawEntry witness split 44125 frame ∧ Lift.Compatible 14 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 44125 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 44125 (Lift.period 14) = turns split :=
  Lift.order (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=44125) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (44125+i)) 1212 (-2,-2) :=
  Lift.carried (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=44125) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 212 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 44125 frame ∧
      Highway (fun i => orbit v (44125+i)) (Lift.period 14) (twice frame.unit) :=
  Completion.every (B:=212) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref16x958
