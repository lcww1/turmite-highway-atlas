import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef16x630 171 0xf01001100000100200300000000100200000100200300400000100200300000100200000100200000100000000100200300000100000000100200300400500000000100200300400000000000100000000000000000000000100000000000100200000000100000000100000100000100200000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e 28 "" 16384 4223
#last_grid gridRef16x630 runRef16x630

namespace Ref16x630
def rule := Lift.literal 170 [14, 30, 46, 62, 78, 93, 94, 97, 99, 101, 102, 104, 105, 108, 109, 110, 112, 113, 114, 115, 116, 117, 118, 120, 121, 122, 127, 128, 134, 135, 137, 141, 142, 144, 147, 150, 154, 159, 162, 163, 167]
def split : Second.Split 14 := ⟨3,3,0,8,9,14,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-14,-5),.south⟩
def schedule := 0xf01001100000100200300000000100200000100200300400000100200300000100200000100200000100000000100200300000100000000100200300400500000000100200300400000000000100000000000000000000000100000000000100200000000100000000100000100000100200000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e

theorem valid : Carrier.Law rule 171 schedule :=
  Lift.checked (k:=170) (rs:=[14, 30, 46, 62, 78, 93, 94, 97, 99, 101, 102, 104, 105, 108, 109, 110, 112, 113, 114, 115, 116, 117, 118, 120, 121, 122, 127, 128, 134, 135, 137, 141, 142, 144, 147, 150, 154, 159, 162, 163, 167]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 14 rule :=
  Lift.compatible (k:=170) (rs:=[14, 30, 46, 62, 78, 93, 94, 97, 99, 101, 102, 104, 105, 108, 109, 110, 112, 113, 114, 115, 116, 117, 118, 120, 121, 122, 127, 128, 134, 135, 137, 141, 142, 144, 147, 150, 154, 159, 162, 163, 167]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 171 schedule 4223 (start 28) gridRef16x630 := runRef16x630

theorem grid : Lift.gate 171 22 28 frame split 40823
    (Carrier.stop 171 schedule gridRef16x630) = true := by decide +kernel

theorem entered : Lift.Entry rule 40823 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-24,-15,40,30⟩ 170 28 40823
    (Carrier.stop 171 schedule gridRef16x630) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 40823 ≤ 170 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 40823 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 167 [14, 30, 46, 62, 78, 93, 94, 97, 99, 101, 102, 104, 105, 108, 109, 110, 112, 113, 114, 115, 116, 117, 118, 120, 121, 122, 127, 128, 134, 135, 137, 141, 142, 144, 147, 150, 154, 159, 162, 163, 167]

theorem transferred : RawEntry witness split 40823 frame ∧ Lift.Compatible 14 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 40823 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 40823 (Lift.period 14) = turns split :=
  Lift.order (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=40823) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (40823+i)) 1212 (-2,-2) :=
  Lift.carried (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=40823) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 170 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 40823 frame ∧
      Highway (fun i => orbit v (40823+i)) (Lift.period 14) (twice frame.unit) :=
  Completion.every (B:=170) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref16x630
