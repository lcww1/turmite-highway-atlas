import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef14x597 161 0xd00e00f01001100000000100200300400500000100200300000100200000100000000100200300400000100200300400500600000100000100000100000100200000100200300400500000000000100200300400500000100200300000100200300000000100000000100000000100000000000100000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 11 "" 16384 1672
#last_grid gridRef14x597 runRef14x597

namespace Ref14x597
def rule := Lift.literal 160 [12, 26, 40, 54, 68, 81, 82, 84, 85, 86, 88, 89, 91, 92, 94, 95, 99, 103, 109, 110, 111, 117, 120, 122, 124, 126, 133, 138, 139, 141, 144, 148, 154, 155]
def split : Second.Split 12 := ⟨5,9,0,4,1,12,rfl,rfl,rfl⟩
def frame : Frame := ⟨(19,-7),.east⟩
def schedule := 0xd00e00f01001100000000100200300400500000100200300000100200000100000000100200300400000100200300400500600000100000100000100000100200000100200300400500000000000100200300400500000100200300000100200300000000100000000100000000100000000000100000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 161 schedule :=
  Lift.checked (k:=160) (rs:=[12, 26, 40, 54, 68, 81, 82, 84, 85, 86, 88, 89, 91, 92, 94, 95, 99, 103, 109, 110, 111, 117, 120, 122, 124, 126, 133, 138, 139, 141, 144, 148, 154, 155]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=160) (rs:=[12, 26, 40, 54, 68, 81, 82, 84, 85, 86, 88, 89, 91, 92, 94, 95, 99, 103, 109, 110, 111, 117, 120, 122, 124, 126, 133, 138, 139, 141, 144, 148, 154, 155]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 161 schedule 1672 (start 11) gridRef14x597 := runRef14x597

theorem grid : Lift.gate 161 19 11 frame split 20582
    (Carrier.stop 161 schedule gridRef14x597) = true := by decide +kernel

theorem entered : Lift.Entry rule 20582 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-7,-14,28,28⟩ 160 11 20582
    (Carrier.stop 161 schedule gridRef14x597) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 20582 ≤ 160 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 20582 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 155 [12, 26, 40, 54, 68, 81, 82, 84, 85, 86, 88, 89, 91, 92, 94, 95, 99, 103, 109, 110, 111, 117, 120, 122, 124, 126, 133, 138, 139, 141, 144, 148, 154, 155]

theorem transferred : RawEntry witness split 20582 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 20582 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 20582 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=20582) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (20582+i)) 1052 (2,-2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=20582) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 160 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 20582 frame ∧
      Highway (fun i => orbit v (20582+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=160) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref14x597
