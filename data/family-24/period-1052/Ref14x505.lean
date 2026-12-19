import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef14x505 233 0xd00000100000100200300000100000000000000100200300400500600700800900a00000100200300400000100200000000000000100000000100000000100000100200300400500000000000000100200300000000000000100200000100000100200300000100000100200000000000000000000100200300000000000000000100200000100000000000000100200000100200000100200000000100200000100200000100000100200300000000000100200300000100200300400500000100000100200300000100200300400500000000100200000000100200300000100000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 26 "" 16384 7863
#last_grid gridRef14x505 runRef14x505

namespace Ref14x505
def rule := Lift.literal 232 [12, 26, 40, 54, 68, 81, 82, 84, 88, 89, 92, 93, 99, 103, 105, 111, 115, 116, 117, 121, 123, 126, 129, 130, 133, 136, 139, 140, 141, 142, 144, 147, 148, 149, 150, 151, 155, 156, 157, 158, 159, 160, 163, 165, 169, 171, 174, 175, 176, 177, 181, 182, 183, 184, 190, 192, 193, 195, 196, 198, 199, 200, 201, 204, 209, 220, 221, 222, 223, 225, 229, 231]
def split : Second.Split 12 := ⟨6,5,1,3,5,11,rfl,rfl,rfl⟩
def frame : Frame := ⟨(22,-6),.east⟩
def schedule := 0xd00000100000100200300000100000000000000100200300400500600700800900a00000100200300400000100200000000000000100000000100000000100000100200300400500000000000000100200300000000000000100200000100000100200300000100000100200000000000000000000100200300000000000000000100200000100000000000000100200000100200000100200000000100200000100200000100000100200300000000000100200300000100200300400500000100000100200300000100200300400500000000100200000000100200300000100000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 233 schedule :=
  Lift.checked (k:=232) (rs:=[12, 26, 40, 54, 68, 81, 82, 84, 88, 89, 92, 93, 99, 103, 105, 111, 115, 116, 117, 121, 123, 126, 129, 130, 133, 136, 139, 140, 141, 142, 144, 147, 148, 149, 150, 151, 155, 156, 157, 158, 159, 160, 163, 165, 169, 171, 174, 175, 176, 177, 181, 182, 183, 184, 190, 192, 193, 195, 196, 198, 199, 200, 201, 204, 209, 220, 221, 222, 223, 225, 229, 231]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=232) (rs:=[12, 26, 40, 54, 68, 81, 82, 84, 88, 89, 92, 93, 99, 103, 105, 111, 115, 116, 117, 121, 123, 126, 129, 130, 133, 136, 139, 140, 141, 142, 144, 147, 148, 149, 150, 151, 155, 156, 157, 158, 159, 160, 163, 165, 169, 171, 174, 175, 176, 177, 181, 182, 183, 184, 190, 192, 193, 195, 196, 198, 199, 200, 201, 204, 209, 220, 221, 222, 223, 225, 229, 231]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 233 schedule 7863 (start 26) gridRef14x505 := runRef14x505

theorem grid : Lift.gate 233 26 26 frame split 75128
    (Carrier.stop 233 schedule gridRef14x505) = true := by decide +kernel

theorem entered : Lift.Entry rule 75128 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-22,-20,46,42⟩ 232 26 75128
    (Carrier.stop 233 schedule gridRef14x505) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 75128 ≤ 232 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 75128 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 231 [12, 26, 40, 54, 68, 81, 82, 84, 88, 89, 92, 93, 99, 103, 105, 111, 115, 116, 117, 121, 123, 126, 129, 130, 133, 136, 139, 140, 141, 142, 144, 147, 148, 149, 150, 151, 155, 156, 157, 158, 159, 160, 163, 165, 169, 171, 174, 175, 176, 177, 181, 182, 183, 184, 190, 192, 193, 195, 196, 198, 199, 200, 201, 204, 209, 220, 221, 222, 223, 225, 229, 231]

theorem transferred : RawEntry witness split 75128 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 75128 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 75128 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=75128) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (75128+i)) 1052 (2,-2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=75128) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 232 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 75128 frame ∧
      Highway (fun i => orbit v (75128+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=232) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref14x505
