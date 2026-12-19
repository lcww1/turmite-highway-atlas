import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef14x104 158 0xd00e00000100000100200000000100200300400500600700800000100200300000000100200300400500600700000000000100000100200000000100200300400500000000000000100000100200300000000000000000100200300000000100000000100000000000100200000000100000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 14 "" 16384 3756
#last_grid gridRef14x104 runRef14x104

namespace Ref14x104
def rule := Lift.literal 157 [12, 26, 40, 54, 68, 81, 82, 84, 85, 88, 89, 90, 92, 93, 95, 96, 100, 101, 102, 103, 104, 108, 110, 111, 112, 113, 119, 120, 123, 125, 126, 127, 135, 136, 140, 149, 150, 153, 155]
def split : Second.Split 12 := ⟨0,8,0,9,2,12,rfl,rfl,rfl⟩
def frame : Frame := ⟨(16,11),.north⟩
def schedule := 0xd00e00000100000100200000000100200300400500600700800000100200300000000100200300400500600700000000000100000100200000000100200300400500000000000000100000100200300000000000000000100200300000000100000000100000000000100200000000100000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 158 schedule :=
  Lift.checked (k:=157) (rs:=[12, 26, 40, 54, 68, 81, 82, 84, 85, 88, 89, 90, 92, 93, 95, 96, 100, 101, 102, 103, 104, 108, 110, 111, 112, 113, 119, 120, 123, 125, 126, 127, 135, 136, 140, 149, 150, 153, 155]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=157) (rs:=[12, 26, 40, 54, 68, 81, 82, 84, 85, 88, 89, 90, 92, 93, 95, 96, 100, 101, 102, 103, 104, 108, 110, 111, 112, 113, 119, 120, 123, 125, 126, 127, 135, 136, 140, 149, 150, 153, 155]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 158 schedule 3756 (start 14) gridRef14x104 := runRef14x104

theorem grid : Lift.gate 158 13 14 frame split 31759
    (Carrier.stop 158 schedule gridRef14x104) = true := by decide +kernel

theorem entered : Lift.Entry rule 31759 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-10,-14,30,27⟩ 157 14 31759
    (Carrier.stop 158 schedule gridRef14x104) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 31759 ≤ 157 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 31759 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 155 [12, 26, 40, 54, 68, 81, 82, 84, 85, 88, 89, 90, 92, 93, 95, 96, 100, 101, 102, 103, 104, 108, 110, 111, 112, 113, 119, 120, 123, 125, 126, 127, 135, 136, 140, 149, 150, 153, 155]

theorem transferred : RawEntry witness split 31759 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 31759 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 31759 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=31759) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (31759+i)) 1052 (2,2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=31759) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 157 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 31759 frame ∧
      Highway (fun i => orbit v (31759+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=157) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref14x104
