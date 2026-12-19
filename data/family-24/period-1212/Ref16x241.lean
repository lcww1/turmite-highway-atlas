import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef16x241 201 0xf00000100000100000000100200000100000100200300400500600000000000000100000000000000000100000000000100200000000000000100000000000100200300400500000100000100200000100000100200300400000000100200000100000000000000000000100200000000000000100000000000000000100000100200000100000100200300000000100200000100000000100000100200300000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e 25 "" 16384 9165
#last_grid gridRef16x241 runRef16x241

namespace Ref16x241
def rule := Lift.literal 200 [14, 30, 46, 62, 78, 93, 94, 98, 100, 101, 103, 106, 107, 111, 113, 116, 118, 119, 120, 121, 122, 124, 125, 126, 127, 130, 131, 132, 133, 134, 135, 137, 140, 141, 146, 148, 151, 153, 159, 160, 161, 163, 164, 165, 166, 169, 170, 171, 173, 174, 175, 176, 177, 179, 180, 181, 182, 189, 191, 194, 195, 197, 199]
def split : Second.Split 14 := ⟨1,3,1,10,9,13,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-6,-11),.south⟩
def schedule := 0xf00000100000100000000100200000100000100200300400500600000000000000100000000000000000100000000000100200000000000000100000000000100200300400500000100000100200000100000100200300400000000100200000100000000000000000000100200000000000000100000000000000000100000100200000100000100200300000000100200000100000000100000100200300000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e

theorem valid : Carrier.Law rule 201 schedule :=
  Lift.checked (k:=200) (rs:=[14, 30, 46, 62, 78, 93, 94, 98, 100, 101, 103, 106, 107, 111, 113, 116, 118, 119, 120, 121, 122, 124, 125, 126, 127, 130, 131, 132, 133, 134, 135, 137, 140, 141, 146, 148, 151, 153, 159, 160, 161, 163, 164, 165, 166, 169, 170, 171, 173, 174, 175, 176, 177, 179, 180, 181, 182, 189, 191, 194, 195, 197, 199]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 14 rule :=
  Lift.compatible (k:=200) (rs:=[14, 30, 46, 62, 78, 93, 94, 98, 100, 101, 103, 106, 107, 111, 113, 116, 118, 119, 120, 121, 122, 124, 125, 126, 127, 130, 131, 132, 133, 134, 135, 137, 140, 141, 146, 148, 151, 153, 159, 160, 161, 163, 164, 165, 166, 169, 170, 171, 173, 174, 175, 176, 177, 179, 180, 181, 182, 189, 191, 194, 195, 197, 199]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 201 schedule 9165 (start 25) gridRef16x241 := runRef16x241

theorem grid : Lift.gate 201 13 25 frame split 67579
    (Carrier.stop 201 schedule gridRef16x241) = true := by decide +kernel

theorem entered : Lift.Entry rule 67579 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-21,-12,41,38⟩ 200 25 67579
    (Carrier.stop 201 schedule gridRef16x241) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 67579 ≤ 200 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 67579 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 199 [14, 30, 46, 62, 78, 93, 94, 98, 100, 101, 103, 106, 107, 111, 113, 116, 118, 119, 120, 121, 122, 124, 125, 126, 127, 130, 131, 132, 133, 134, 135, 137, 140, 141, 146, 148, 151, 153, 159, 160, 161, 163, 164, 165, 166, 169, 170, 171, 173, 174, 175, 176, 177, 179, 180, 181, 182, 189, 191, 194, 195, 197, 199]

theorem transferred : RawEntry witness split 67579 frame ∧ Lift.Compatible 14 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 67579 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 67579 (Lift.period 14) = turns split :=
  Lift.order (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=67579) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (67579+i)) 1212 (-2,-2) :=
  Lift.carried (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=67579) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 200 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 67579 frame ∧
      Highway (fun i => orbit v (67579+i)) (Lift.period 14) (twice frame.unit) :=
  Completion.every (B:=200) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref16x241
