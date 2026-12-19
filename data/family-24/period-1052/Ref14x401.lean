import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef14x401 189 0xd00e00000100000100200300000100200300000000100200000000000000100200300400000100200300000100200000100000000000100200300000100000000100000100000000000100200300000000100000000000000100000000000000000000100200300000100000100200300000000100000100200000100200000100000100000000100200300400000000000100200000100200000100200000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 15 "" 16384 3802
#last_grid gridRef14x401 runRef14x401

namespace Ref14x401
def rule := Lift.literal 188 [12, 26, 40, 54, 68, 82, 83, 86, 89, 92, 93, 94, 99, 100, 102, 104, 107, 110, 112, 113, 117, 119, 123, 124, 125, 126, 127, 128, 130, 131, 132, 133, 135, 136, 140, 141, 142, 144, 146, 147, 149, 153, 154, 155, 157, 160, 164, 169, 170, 171, 172, 175, 176, 180, 184, 186]
def split : Second.Split 12 := ⟨2,8,11,7,2,1,rfl,rfl,rfl⟩
def frame : Frame := ⟨(11,-21),.east⟩
def schedule := 0xd00e00000100000100200300000100200300000000100200000000000000100200300400000100200300000100200000100000000000100200300000100000000100000100000000000100200300000000100000000000000100000000000000000000100200300000100000100200300000000100000100200000100200000100000100000000100200300400000000000100200000100200000100200000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 189 schedule :=
  Lift.checked (k:=188) (rs:=[12, 26, 40, 54, 68, 82, 83, 86, 89, 92, 93, 94, 99, 100, 102, 104, 107, 110, 112, 113, 117, 119, 123, 124, 125, 126, 127, 128, 130, 131, 132, 133, 135, 136, 140, 141, 142, 144, 146, 147, 149, 153, 154, 155, 157, 160, 164, 169, 170, 171, 172, 175, 176, 180, 184, 186]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=188) (rs:=[12, 26, 40, 54, 68, 82, 83, 86, 89, 92, 93, 94, 99, 100, 102, 104, 107, 110, 112, 113, 117, 119, 123, 124, 125, 126, 127, 128, 130, 131, 132, 133, 135, 136, 140, 141, 142, 144, 146, 147, 149, 153, 154, 155, 157, 160, 164, 169, 170, 171, 172, 175, 176, 180, 184, 186]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 189 schedule 3802 (start 15) gridRef14x401 := runRef14x401

theorem grid : Lift.gate 189 15 15 frame split 36778
    (Carrier.stop 189 schedule gridRef14x401) = true := by decide +kernel

theorem entered : Lift.Entry rule 36778 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-11,-24,24,41⟩ 188 15 36778
    (Carrier.stop 189 schedule gridRef14x401) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 36778 ≤ 188 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 36778 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 186 [12, 26, 40, 54, 68, 82, 83, 86, 89, 92, 93, 94, 99, 100, 102, 104, 107, 110, 112, 113, 117, 119, 123, 124, 125, 126, 127, 128, 130, 131, 132, 133, 135, 136, 140, 141, 142, 144, 146, 147, 149, 153, 154, 155, 157, 160, 164, 169, 170, 171, 172, 175, 176, 180, 184, 186]

theorem transferred : RawEntry witness split 36778 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 36778 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 36778 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=36778) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (36778+i)) 1052 (2,-2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=36778) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 188 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 36778 frame ∧
      Highway (fun i => orbit v (36778+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=188) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref14x401
