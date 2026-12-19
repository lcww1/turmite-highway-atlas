import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef16x706 203 0xf00000100200000100000100200000100200000100200300400500600000100200300000000000000000000000100000000100200300000100000000100200300000000000100000100200300000100000000100200000100200000100000000000000100200300000000100200300400500000000000100000000000100200300400000100200300400500000100200000000000100000000100200300400000100000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e 18 "" 16384 5332
#last_grid gridRef16x706 runRef16x706

namespace Ref16x706
def rule := Lift.literal 202 [14, 30, 46, 62, 78, 93, 94, 96, 101, 102, 104, 105, 106, 109, 115, 120, 121, 122, 124, 125, 126, 132, 133, 137, 138, 139, 140, 142, 145, 148, 149, 151, 155, 157, 158, 159, 163, 164, 166, 170, 171, 173, 174, 175, 176, 177, 178, 179, 183, 190, 193, 196, 198, 201]
def split : Second.Split 14 := ⟨8,4,13,3,8,1,rfl,rfl,rfl⟩
def frame : Frame := ⟨(19,-5),.east⟩
def schedule := 0xf00000100200000100000100200000100200000100200300400500600000100200300000000000000000000000100000000100200300000100000000100200300000000000100000100200300000100000000100200000100200000100000000000000100200300000000100200300400500000000000100000000000100200300400000100200300400500000100200000000000100000000100200300400000100000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e

theorem valid : Carrier.Law rule 203 schedule :=
  Lift.checked (k:=202) (rs:=[14, 30, 46, 62, 78, 93, 94, 96, 101, 102, 104, 105, 106, 109, 115, 120, 121, 122, 124, 125, 126, 132, 133, 137, 138, 139, 140, 142, 145, 148, 149, 151, 155, 157, 158, 159, 163, 164, 166, 170, 171, 173, 174, 175, 176, 177, 178, 179, 183, 190, 193, 196, 198, 201]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 14 rule :=
  Lift.compatible (k:=202) (rs:=[14, 30, 46, 62, 78, 93, 94, 96, 101, 102, 104, 105, 106, 109, 115, 120, 121, 122, 124, 125, 126, 132, 133, 137, 138, 139, 140, 142, 145, 148, 149, 151, 155, 157, 158, 159, 163, 164, 166, 170, 171, 173, 174, 175, 176, 177, 178, 179, 183, 190, 193, 196, 198, 201]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 203 schedule 5332 (start 18) gridRef16x706 := runRef16x706

theorem grid : Lift.gate 203 28 18 frame split 56006
    (Carrier.stop 203 schedule gridRef16x706) = true := by decide +kernel

theorem entered : Lift.Entry rule 56006 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-14,-21,35,39⟩ 202 18 56006
    (Carrier.stop 203 schedule gridRef16x706) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 56006 ≤ 202 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 56006 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 201 [14, 30, 46, 62, 78, 93, 94, 96, 101, 102, 104, 105, 106, 109, 115, 120, 121, 122, 124, 125, 126, 132, 133, 137, 138, 139, 140, 142, 145, 148, 149, 151, 155, 157, 158, 159, 163, 164, 166, 170, 171, 173, 174, 175, 176, 177, 178, 179, 183, 190, 193, 196, 198, 201]

theorem transferred : RawEntry witness split 56006 frame ∧ Lift.Compatible 14 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 56006 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 56006 (Lift.period 14) = turns split :=
  Lift.order (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=56006) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (56006+i)) 1212 (2,-2) :=
  Lift.carried (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=56006) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 202 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 56006 frame ∧
      Highway (fun i => orbit v (56006+i)) (Lift.period 14) (twice frame.unit) :=
  Completion.every (B:=202) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref16x706
