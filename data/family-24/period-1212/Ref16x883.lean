import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef16x883 186 0xf01001101201301401501600000000100000000000000100000100200300000000000100000100000100200000000100000100000100200300000000000000100200000100200300000000000100200300400500000100000100200000000000000000100200300000000000000000000000000000100200300000100200000100200300000000000000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e 11 "" 16384 3298
#last_grid gridRef16x883 runRef16x883

namespace Ref16x883
def rule := Lift.literal 185 [14, 30, 46, 62, 78, 93, 94, 95, 96, 97, 101, 104, 108, 109, 110, 111, 112, 113, 114, 115, 116, 120, 121, 122, 123, 124, 127, 129, 135, 136, 137, 141, 144, 145, 146, 147, 151, 153, 155, 156, 159, 161, 163, 164, 165, 169, 171, 172, 173, 174, 176, 177]
def split : Second.Split 14 := ⟨7,6,1,4,6,13,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-3,-20),.south⟩
def schedule := 0xf01001101201301401501600000000100000000000000100000100200300000000000100000100000100200000000100000100000100200300000000000000100200000100200300000000000100200300400500000100000100200000000000000000100200300000000000000000000000000000100200300000100200000100200300000000000000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e

theorem valid : Carrier.Law rule 186 schedule :=
  Lift.checked (k:=185) (rs:=[14, 30, 46, 62, 78, 93, 94, 95, 96, 97, 101, 104, 108, 109, 110, 111, 112, 113, 114, 115, 116, 120, 121, 122, 123, 124, 127, 129, 135, 136, 137, 141, 144, 145, 146, 147, 151, 153, 155, 156, 159, 161, 163, 164, 165, 169, 171, 172, 173, 174, 176, 177]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 14 rule :=
  Lift.compatible (k:=185) (rs:=[14, 30, 46, 62, 78, 93, 94, 95, 96, 97, 101, 104, 108, 109, 110, 111, 112, 113, 114, 115, 116, 120, 121, 122, 123, 124, 127, 129, 135, 136, 137, 141, 144, 145, 146, 147, 151, 153, 155, 156, 159, 161, 163, 164, 165, 169, 171, 172, 173, 174, 176, 177]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 186 schedule 3298 (start 11) gridRef16x883 := runRef16x883

theorem grid : Lift.gate 186 13 11 frame split 35485
    (Carrier.stop 186 schedule gridRef16x883) = true := by decide +kernel

theorem entered : Lift.Entry rule 35485 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-7,-21,28,37⟩ 185 11 35485
    (Carrier.stop 186 schedule gridRef16x883) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 35485 ≤ 185 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 35485 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 177 [14, 30, 46, 62, 78, 93, 94, 95, 96, 97, 101, 104, 108, 109, 110, 111, 112, 113, 114, 115, 116, 120, 121, 122, 123, 124, 127, 129, 135, 136, 137, 141, 144, 145, 146, 147, 151, 153, 155, 156, 159, 161, 163, 164, 165, 169, 171, 172, 173, 174, 176, 177]

theorem transferred : RawEntry witness split 35485 frame ∧ Lift.Compatible 14 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 35485 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 35485 (Lift.period 14) = turns split :=
  Lift.order (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=35485) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (35485+i)) 1212 (-2,-2) :=
  Lift.carried (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=35485) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 185 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 35485 frame ∧
      Highway (fun i => orbit v (35485+i)) (Lift.period 14) (twice frame.unit) :=
  Completion.every (B:=185) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref16x883
