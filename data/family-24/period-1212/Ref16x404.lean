import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef16x404 171 0xf00000000100000000100200000000000000100200000100000000000100200000000100200000000100200000100000000100000000100200300000000000000000100200300400000000000100000000000000000000000100000000000100200000000100000000100000100000100200000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e 23 "" 16384 4017
#last_grid gridRef16x404 runRef16x404

namespace Ref16x404
def rule := Lift.literal 170 [14, 30, 46, 62, 78, 93, 94, 97, 99, 101, 102, 104, 105, 108, 109, 110, 112, 113, 114, 115, 116, 117, 118, 120, 121, 122, 127, 128, 129, 130, 131, 135, 136, 138, 139, 141, 144, 145, 148, 149, 152, 153, 154, 156, 159, 160, 161, 162, 165, 166, 168, 169]
def split : Second.Split 14 := ⟨9,12,0,2,0,14,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-14,-5),.south⟩
def schedule := 0xf00000000100000000100200000000000000100200000100000000000100200000000100200000000100200000100000000100000000100200300000000000000000100200300400000000000100000000000000000000000100000000000100200000000100000000100000100000100200000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e

theorem valid : Carrier.Law rule 171 schedule :=
  Lift.checked (k:=170) (rs:=[14, 30, 46, 62, 78, 93, 94, 97, 99, 101, 102, 104, 105, 108, 109, 110, 112, 113, 114, 115, 116, 117, 118, 120, 121, 122, 127, 128, 129, 130, 131, 135, 136, 138, 139, 141, 144, 145, 148, 149, 152, 153, 154, 156, 159, 160, 161, 162, 165, 166, 168, 169]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 14 rule :=
  Lift.compatible (k:=170) (rs:=[14, 30, 46, 62, 78, 93, 94, 97, 99, 101, 102, 104, 105, 108, 109, 110, 112, 113, 114, 115, 116, 117, 118, 120, 121, 122, 127, 128, 129, 130, 131, 135, 136, 138, 139, 141, 144, 145, 148, 149, 152, 153, 154, 156, 159, 160, 161, 162, 165, 166, 168, 169]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 171 schedule 4017 (start 23) gridRef16x404 := runRef16x404

theorem grid : Lift.gate 171 19 23 frame split 34499
    (Carrier.stop 171 schedule gridRef16x404) = true := by decide +kernel

theorem entered : Lift.Entry rule 34499 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-19,-12,31,27⟩ 170 23 34499
    (Carrier.stop 171 schedule gridRef16x404) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 34499 ≤ 170 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 34499 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 169 [14, 30, 46, 62, 78, 93, 94, 97, 99, 101, 102, 104, 105, 108, 109, 110, 112, 113, 114, 115, 116, 117, 118, 120, 121, 122, 127, 128, 129, 130, 131, 135, 136, 138, 139, 141, 144, 145, 148, 149, 152, 153, 154, 156, 159, 160, 161, 162, 165, 166, 168, 169]

theorem transferred : RawEntry witness split 34499 frame ∧ Lift.Compatible 14 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 34499 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 34499 (Lift.period 14) = turns split :=
  Lift.order (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=34499) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (34499+i)) 1212 (-2,-2) :=
  Lift.carried (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=34499) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 170 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 34499 frame ∧
      Highway (fun i => orbit v (34499+i)) (Lift.period 14) (twice frame.unit) :=
  Completion.every (B:=170) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref16x404
