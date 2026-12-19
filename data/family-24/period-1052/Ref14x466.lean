import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef14x466 221 0xd00000100000000100200000000100200300400500600700800000000100200300400000100200300400000100000000100200300400500600700800000100200000100200000100000000000000100000100000000000100000100200300000000100000000100200300000000000000000000000000000000100000100200300000100000100000100000000000100200300400500000000100200300400000000000000100000100200300400500600000000100000100000000000100200000100200300400000100200300000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 14 "" 16384 4128
#last_grid gridRef14x466 runRef14x466

namespace Ref14x466
def rule := Lift.literal 220 [12, 26, 40, 54, 68, 81, 82, 83, 87, 92, 95, 96, 97, 99, 101, 102, 109, 111, 112, 113, 114, 119, 120, 126, 127, 128, 130, 132, 134, 138, 140, 141, 142, 143, 144, 145, 146, 147, 148, 149, 153, 154, 156, 157, 161, 163, 164, 165, 167, 169, 170, 171, 172, 174, 177, 180, 189, 190, 192, 197, 202, 203, 212, 213, 216, 217, 219]
def split : Second.Split 12 := ⟨6,8,1,3,2,11,rfl,rfl,rfl⟩
def frame : Frame := ⟨(17,-19),.east⟩
def schedule := 0xd00000100000000100200000000100200300400500600700800000000100200300400000100200300400000100000000100200300400500600700800000100200000100200000100000000000000100000100000000000100000100200300000000100000000100200300000000000000000000000000000000100000100200300000100000100000100000000000100200300400500000000100200300400000000000000100000100200300400500600000000100000100000000000100200000100200300400000100200300000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 221 schedule :=
  Lift.checked (k:=220) (rs:=[12, 26, 40, 54, 68, 81, 82, 83, 87, 92, 95, 96, 97, 99, 101, 102, 109, 111, 112, 113, 114, 119, 120, 126, 127, 128, 130, 132, 134, 138, 140, 141, 142, 143, 144, 145, 146, 147, 148, 149, 153, 154, 156, 157, 161, 163, 164, 165, 167, 169, 170, 171, 172, 174, 177, 180, 189, 190, 192, 197, 202, 203, 212, 213, 216, 217, 219]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=220) (rs:=[12, 26, 40, 54, 68, 81, 82, 83, 87, 92, 95, 96, 97, 99, 101, 102, 109, 111, 112, 113, 114, 119, 120, 126, 127, 128, 130, 132, 134, 138, 140, 141, 142, 143, 144, 145, 146, 147, 148, 149, 153, 154, 156, 157, 161, 163, 164, 165, 167, 169, 170, 171, 172, 174, 177, 180, 189, 190, 192, 197, 202, 203, 212, 213, 216, 217, 219]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 221 schedule 4128 (start 14) gridRef14x466 := runRef14x466

theorem grid : Lift.gate 221 15 14 frame split 34306
    (Carrier.stop 221 schedule gridRef14x466) = true := by decide +kernel

theorem entered : Lift.Entry rule 34306 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-10,-22,30,28⟩ 220 14 34306
    (Carrier.stop 221 schedule gridRef14x466) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 34306 ≤ 220 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 34306 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 219 [12, 26, 40, 54, 68, 81, 82, 83, 87, 92, 95, 96, 97, 99, 101, 102, 109, 111, 112, 113, 114, 119, 120, 126, 127, 128, 130, 132, 134, 138, 140, 141, 142, 143, 144, 145, 146, 147, 148, 149, 153, 154, 156, 157, 161, 163, 164, 165, 167, 169, 170, 171, 172, 174, 177, 180, 189, 190, 192, 197, 202, 203, 212, 213, 216, 217, 219]

theorem transferred : RawEntry witness split 34306 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 34306 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 34306 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=34306) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (34306+i)) 1052 (2,-2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=34306) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 220 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 34306 frame ∧
      Highway (fun i => orbit v (34306+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=220) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref14x466
