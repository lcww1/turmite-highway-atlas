import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef14x688 142 0xd00e00000000000100000000000000100200300000100000000000100000000100000100200300400000000000100200300000100200000100200300000100000000000100000100200300400500600700800000000100000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 11 "" 16384 1565
#last_grid gridRef14x688 runRef14x688

namespace Ref14x688
def rule := Lift.literal 141 [12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 95, 97, 98, 99, 101, 105, 108, 112, 113, 114, 119, 121, 122, 124, 125, 126, 128, 132, 133, 134, 135, 137, 138, 139]
def split : Second.Split 12 := ⟨4,8,12,5,2,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(0,-17),.south⟩
def schedule := 0xd00e00000000000100000000000000100200300000100000000000100000000100000100200300400000000000100200300000100200000100200300000100000000000100000100200300400500600700800000000100000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 142 schedule :=
  Lift.checked (k:=141) (rs:=[12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 95, 97, 98, 99, 101, 105, 108, 112, 113, 114, 119, 121, 122, 124, 125, 126, 128, 132, 133, 134, 135, 137, 138, 139]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=141) (rs:=[12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 95, 97, 98, 99, 101, 105, 108, 112, 113, 114, 119, 121, 122, 124, 125, 126, 128, 132, 133, 134, 135, 137, 138, 139]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 142 schedule 1565 (start 11) gridRef14x688 := runRef14x688

theorem grid : Lift.gate 142 13 11 frame split 16987
    (Carrier.stop 142 schedule gridRef14x688) = true := by decide +kernel

theorem entered : Lift.Entry rule 16987 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-7,-18,21,26⟩ 141 11 16987
    (Carrier.stop 142 schedule gridRef14x688) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 16987 ≤ 141 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 16987 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 139 [12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 95, 97, 98, 99, 101, 105, 108, 112, 113, 114, 119, 121, 122, 124, 125, 126, 128, 132, 133, 134, 135, 137, 138, 139]

theorem transferred : RawEntry witness split 16987 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 16987 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 16987 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=16987) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (16987+i)) 1052 (-2,-2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=16987) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 141 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 16987 frame ∧
      Highway (fun i => orbit v (16987+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=141) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref14x688
