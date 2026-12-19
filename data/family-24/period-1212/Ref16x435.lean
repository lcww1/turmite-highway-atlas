import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef16x435 156 0xf01000000000000100200000000100200000100000100200300000000100200300000100000100000000000100200300400000000000100000000000000000000000100000000000100200000000100000000100000100000100200000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e 21 "" 16384 3121
#last_grid gridRef16x435 runRef16x435

namespace Ref16x435
def rule := Lift.literal 155 [14, 30, 46, 62, 78, 93, 94, 97, 99, 101, 102, 104, 105, 108, 109, 110, 112, 113, 114, 115, 116, 117, 118, 120, 121, 122, 127, 128, 129, 131, 133, 137, 138, 142, 144, 147, 148, 151, 152, 153]
def split : Second.Split 14 := ⟨2,3,0,9,9,14,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-14,-5),.south⟩
def schedule := 0xf01000000000000100200000000100200000100000100200300000000100200300000100000100000000000100200300400000000000100000000000000000000000100000000000100200000000100000000100000100000100200000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e

theorem valid : Carrier.Law rule 156 schedule :=
  Lift.checked (k:=155) (rs:=[14, 30, 46, 62, 78, 93, 94, 97, 99, 101, 102, 104, 105, 108, 109, 110, 112, 113, 114, 115, 116, 117, 118, 120, 121, 122, 127, 128, 129, 131, 133, 137, 138, 142, 144, 147, 148, 151, 152, 153]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 14 rule :=
  Lift.compatible (k:=155) (rs:=[14, 30, 46, 62, 78, 93, 94, 97, 99, 101, 102, 104, 105, 108, 109, 110, 112, 113, 114, 115, 116, 117, 118, 120, 121, 122, 127, 128, 129, 131, 133, 137, 138, 142, 144, 147, 148, 151, 152, 153]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 156 schedule 3121 (start 21) gridRef16x435 := runRef16x435

theorem grid : Lift.gate 156 23 21 frame split 31823
    (Carrier.stop 156 schedule gridRef16x435) = true := by decide +kernel

theorem entered : Lift.Entry rule 31823 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-17,-16,32,29⟩ 155 21 31823
    (Carrier.stop 156 schedule gridRef16x435) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 31823 ≤ 155 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 31823 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 153 [14, 30, 46, 62, 78, 93, 94, 97, 99, 101, 102, 104, 105, 108, 109, 110, 112, 113, 114, 115, 116, 117, 118, 120, 121, 122, 127, 128, 129, 131, 133, 137, 138, 142, 144, 147, 148, 151, 152, 153]

theorem transferred : RawEntry witness split 31823 frame ∧ Lift.Compatible 14 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 31823 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 31823 (Lift.period 14) = turns split :=
  Lift.order (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=31823) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (31823+i)) 1212 (-2,-2) :=
  Lift.carried (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=31823) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 155 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 31823 frame ∧
      Highway (fun i => orbit v (31823+i)) (Lift.period 14) (twice frame.unit) :=
  Completion.every (B:=155) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref16x435
