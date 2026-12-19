import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef14x076 204 0xd00000100000100200000100200000100200300000000000000000000000100200000100000000000000000100000100000100000100000000000000000000000100000100000000000000000100000000000000000000000000000000000000100000100200300000100000100000100000000000100200300400500000000100200300400000000000000100000100200300400500600000000100000100000000000100200000100200300400000100200300000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 16 "" 16384 6239
#last_grid gridRef14x076 runRef14x076

namespace Ref14x076
def rule := Lift.literal 203 [12, 26, 40, 54, 68, 81, 82, 83, 87, 92, 95, 96, 97, 99, 101, 102, 109, 111, 112, 113, 114, 119, 120, 126, 127, 128, 130, 132, 134, 138, 140, 141, 142, 143, 144, 145, 146, 147, 148, 149, 150, 151, 153, 154, 155, 156, 157, 159, 161, 162, 163, 164, 165, 166, 167, 169, 171, 173, 175, 176, 177, 178, 179, 181, 184, 185, 186, 187, 188, 189, 190, 194, 197, 200, 202]
def split : Second.Split 12 := ⟨0,5,11,9,5,1,rfl,rfl,rfl⟩
def frame : Frame := ⟨(18,-20),.east⟩
def schedule := 0xd00000100000100200000100200000100200300000000000000000000000100200000100000000000000000100000100000100000100000000000000000000000100000100000000000000000100000000000000000000000000000000000000100000100200300000100000100000100000000000100200300400500000000100200300400000000000000100000100200300400500600000000100000100000000000100200000100200300400000100200300000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 204 schedule :=
  Lift.checked (k:=203) (rs:=[12, 26, 40, 54, 68, 81, 82, 83, 87, 92, 95, 96, 97, 99, 101, 102, 109, 111, 112, 113, 114, 119, 120, 126, 127, 128, 130, 132, 134, 138, 140, 141, 142, 143, 144, 145, 146, 147, 148, 149, 150, 151, 153, 154, 155, 156, 157, 159, 161, 162, 163, 164, 165, 166, 167, 169, 171, 173, 175, 176, 177, 178, 179, 181, 184, 185, 186, 187, 188, 189, 190, 194, 197, 200, 202]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=203) (rs:=[12, 26, 40, 54, 68, 81, 82, 83, 87, 92, 95, 96, 97, 99, 101, 102, 109, 111, 112, 113, 114, 119, 120, 126, 127, 128, 130, 132, 134, 138, 140, 141, 142, 143, 144, 145, 146, 147, 148, 149, 150, 151, 153, 154, 155, 156, 157, 159, 161, 162, 163, 164, 165, 166, 167, 169, 171, 173, 175, 176, 177, 178, 179, 181, 184, 185, 186, 187, 188, 189, 190, 194, 197, 200, 202]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 204 schedule 6239 (start 16) gridRef14x076 := runRef14x076

theorem grid : Lift.gate 204 18 16 frame split 49384
    (Carrier.stop 204 schedule gridRef14x076) = true := by decide +kernel

theorem entered : Lift.Entry rule 49384 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-12,-26,32,39⟩ 203 16 49384
    (Carrier.stop 204 schedule gridRef14x076) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 49384 ≤ 203 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 49384 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 202 [12, 26, 40, 54, 68, 81, 82, 83, 87, 92, 95, 96, 97, 99, 101, 102, 109, 111, 112, 113, 114, 119, 120, 126, 127, 128, 130, 132, 134, 138, 140, 141, 142, 143, 144, 145, 146, 147, 148, 149, 150, 151, 153, 154, 155, 156, 157, 159, 161, 162, 163, 164, 165, 166, 167, 169, 171, 173, 175, 176, 177, 178, 179, 181, 184, 185, 186, 187, 188, 189, 190, 194, 197, 200, 202]

theorem transferred : RawEntry witness split 49384 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 49384 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 49384 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=49384) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (49384+i)) 1052 (2,-2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=49384) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 203 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 49384 frame ∧
      Highway (fun i => orbit v (49384+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=203) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref14x076
