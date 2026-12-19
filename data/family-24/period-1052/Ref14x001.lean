import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef14x001 158 0xd00000000000100200300000000100200300400000000000000000000100200300000000000100200300400500000000100200300000100000100000000000000000000100200000100200000100200000000100000100000100000100200000100200000100200300400500600700000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 11 "" 16384 1741
#last_grid gridRef14x001 runRef14x001

namespace Ref14x001
def rule := Lift.literal 157 [12, 26, 40, 54, 68, 81, 82, 83, 91, 94, 97, 99, 101, 103, 104, 107, 110, 113, 114, 115, 116, 117, 118, 120, 122, 126, 127, 133, 134, 135, 139, 140, 141, 142, 143, 144, 149, 150, 154, 155, 156]
def split : Second.Split 12 := ⟨9,10,11,0,0,1,rfl,rfl,rfl⟩
def frame : Frame := ⟨(18,-6),.east⟩
def schedule := 0xd00000000000100200300000000100200300400000000000000000000100200300000000000100200300400500000000100200300000100000100000000000000000000100200000100200000100200000000100000100000100000100200000100200000100200300400500600700000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 158 schedule :=
  Lift.checked (k:=157) (rs:=[12, 26, 40, 54, 68, 81, 82, 83, 91, 94, 97, 99, 101, 103, 104, 107, 110, 113, 114, 115, 116, 117, 118, 120, 122, 126, 127, 133, 134, 135, 139, 140, 141, 142, 143, 144, 149, 150, 154, 155, 156]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=157) (rs:=[12, 26, 40, 54, 68, 81, 82, 83, 91, 94, 97, 99, 101, 103, 104, 107, 110, 113, 114, 115, 116, 117, 118, 120, 122, 126, 127, 133, 134, 135, 139, 140, 141, 142, 143, 144, 149, 150, 154, 155, 156]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 158 schedule 1741 (start 11) gridRef14x001 := runRef14x001

theorem grid : Lift.gate 158 19 11 frame split 21960
    (Carrier.stop 158 schedule gridRef14x001) = true := by decide +kernel

theorem entered : Lift.Entry rule 21960 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-7,-13,27,27⟩ 157 11 21960
    (Carrier.stop 158 schedule gridRef14x001) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 21960 ≤ 157 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 21960 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 156 [12, 26, 40, 54, 68, 81, 82, 83, 91, 94, 97, 99, 101, 103, 104, 107, 110, 113, 114, 115, 116, 117, 118, 120, 122, 126, 127, 133, 134, 135, 139, 140, 141, 142, 143, 144, 149, 150, 154, 155, 156]

theorem transferred : RawEntry witness split 21960 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 21960 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 21960 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=21960) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (21960+i)) 1052 (2,-2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=21960) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 157 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 21960 frame ∧
      Highway (fun i => orbit v (21960+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=157) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref14x001
