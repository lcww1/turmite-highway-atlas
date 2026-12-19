import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef16x465 159 0xf01000000000100200000000100000100000100000100200300400500000100200000000100200300000100000000000100200300400000000000100000000000000000000000100000000000100200000000100000000100000100000100200000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e 24 "" 16384 2324
#last_grid gridRef16x465 runRef16x465

namespace Ref16x465
def rule := Lift.literal 158 [14, 30, 46, 62, 78, 93, 94, 97, 99, 101, 102, 104, 105, 108, 109, 110, 112, 113, 114, 115, 116, 117, 118, 120, 121, 122, 127, 128, 129, 131, 135, 136, 139, 145, 147, 149, 151, 152, 155, 156]
def split : Second.Split 14 := ⟨9,7,14,2,5,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-15,-6),.south⟩
def schedule := 0xf01000000000100200000000100000100000100000100200300400500000100200000000100200300000100000000000100200300400000000000100000000000000000000000100000000000100200000000100000000100000100000100200000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e

theorem valid : Carrier.Law rule 159 schedule :=
  Lift.checked (k:=158) (rs:=[14, 30, 46, 62, 78, 93, 94, 97, 99, 101, 102, 104, 105, 108, 109, 110, 112, 113, 114, 115, 116, 117, 118, 120, 121, 122, 127, 128, 129, 131, 135, 136, 139, 145, 147, 149, 151, 152, 155, 156]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 14 rule :=
  Lift.compatible (k:=158) (rs:=[14, 30, 46, 62, 78, 93, 94, 97, 99, 101, 102, 104, 105, 108, 109, 110, 112, 113, 114, 115, 116, 117, 118, 120, 121, 122, 127, 128, 129, 131, 135, 136, 139, 145, 147, 149, 151, 152, 155, 156]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 159 schedule 2324 (start 24) gridRef16x465 := runRef16x465

theorem grid : Lift.gate 159 18 24 frame split 27145
    (Carrier.stop 159 schedule gridRef16x465) = true := by decide +kernel

theorem entered : Lift.Entry rule 27145 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-20,-12,32,27⟩ 158 24 27145
    (Carrier.stop 159 schedule gridRef16x465) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 27145 ≤ 158 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 27145 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 156 [14, 30, 46, 62, 78, 93, 94, 97, 99, 101, 102, 104, 105, 108, 109, 110, 112, 113, 114, 115, 116, 117, 118, 120, 121, 122, 127, 128, 129, 131, 135, 136, 139, 145, 147, 149, 151, 152, 155, 156]

theorem transferred : RawEntry witness split 27145 frame ∧ Lift.Compatible 14 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 27145 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 27145 (Lift.period 14) = turns split :=
  Lift.order (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=27145) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (27145+i)) 1212 (-2,-2) :=
  Lift.carried (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=27145) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 158 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 27145 frame ∧
      Highway (fun i => orbit v (27145+i)) (Lift.period 14) (twice frame.unit) :=
  Completion.every (B:=158) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref16x465
