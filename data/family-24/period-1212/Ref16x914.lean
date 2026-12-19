import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef16x914 159 0xf00000100000000000000000100000000000100200000000100000000000100000000000100200300400500000100000100200000000000000000100200300000000000000000000000000000100200300000100200000100200300000000000000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e 11 "" 16384 1789
#last_grid gridRef16x914 runRef16x914

namespace Ref16x914
def rule := Lift.literal 158 [14, 30, 46, 62, 78, 93, 94, 95, 96, 97, 101, 104, 108, 109, 110, 111, 112, 113, 114, 115, 116, 120, 121, 122, 123, 124, 127, 129, 135, 136, 137, 139, 140, 141, 143, 144, 147, 148, 149, 151, 152, 153, 154, 155, 157]
def split : Second.Split 14 := ⟨4,8,14,7,4,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(0,-17),.south⟩
def schedule := 0xf00000100000000000000000100000000000100200000000100000000000100000000000100200300400500000100000100200000000000000000100200300000000000000000000000000000100200300000100200000100200300000000000000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e

theorem valid : Carrier.Law rule 159 schedule :=
  Lift.checked (k:=158) (rs:=[14, 30, 46, 62, 78, 93, 94, 95, 96, 97, 101, 104, 108, 109, 110, 111, 112, 113, 114, 115, 116, 120, 121, 122, 123, 124, 127, 129, 135, 136, 137, 139, 140, 141, 143, 144, 147, 148, 149, 151, 152, 153, 154, 155, 157]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 14 rule :=
  Lift.compatible (k:=158) (rs:=[14, 30, 46, 62, 78, 93, 94, 95, 96, 97, 101, 104, 108, 109, 110, 111, 112, 113, 114, 115, 116, 120, 121, 122, 123, 124, 127, 129, 135, 136, 137, 139, 140, 141, 143, 144, 147, 148, 149, 151, 152, 153, 154, 155, 157]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 159 schedule 1789 (start 11) gridRef16x914 := runRef16x914

theorem grid : Lift.gate 159 13 11 frame split 23947
    (Carrier.stop 159 schedule gridRef16x914) = true := by decide +kernel

theorem entered : Lift.Entry rule 23947 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-7,-18,27,27⟩ 158 11 23947
    (Carrier.stop 159 schedule gridRef16x914) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 23947 ≤ 158 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 23947 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 157 [14, 30, 46, 62, 78, 93, 94, 95, 96, 97, 101, 104, 108, 109, 110, 111, 112, 113, 114, 115, 116, 120, 121, 122, 123, 124, 127, 129, 135, 136, 137, 139, 140, 141, 143, 144, 147, 148, 149, 151, 152, 153, 154, 155, 157]

theorem transferred : RawEntry witness split 23947 frame ∧ Lift.Compatible 14 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 23947 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 23947 (Lift.period 14) = turns split :=
  Lift.order (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=23947) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (23947+i)) 1212 (-2,-2) :=
  Lift.carried (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=23947) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 158 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 23947 frame ∧
      Highway (fun i => orbit v (23947+i)) (Lift.period 14) (twice frame.unit) :=
  Completion.every (B:=158) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref16x914
