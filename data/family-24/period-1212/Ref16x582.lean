import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef16x582 225 0xf01000000100200000100200300000100000100200300000100200000000100000000100200300400500000100000100200000100000000000100000100200300000000000100200300400000000000000000000000100000100200000100000100200300400500000000100000100200000000100000000000100200000000000100200300400500600000100200000100200300000000000000100000100000000100000100200000000100000100200000100000000100200300400000100200300000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e 38 "" 16384 17682
#last_grid gridRef16x582 runRef16x582

namespace Ref16x582
def rule := Lift.literal 224 [14, 30, 46, 62, 78, 93, 94, 98, 103, 104, 106, 109, 111, 112, 115, 117, 118, 120, 122, 123, 124, 125, 129, 132, 139, 140, 141, 144, 145, 146, 148, 149, 152, 154, 155, 161, 163, 166, 168, 169, 170, 171, 172, 173, 174, 179, 180, 181, 185, 187, 188, 189, 191, 194, 196, 202, 203, 205, 206, 209, 213, 215, 219, 222]
def split : Second.Split 14 := ⟨2,12,12,9,0,2,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-18,18),.west⟩
def schedule := 0xf01000000100200000100200300000100000100200300000100200000000100000000100200300400500000100000100200000100000000000100000100200300000000000100200300400000000000000000000000100000100200000100000100200300400500000000100000100200000000100000000000100200000000000100200300400500600000100200000100200300000000000000100000100000000100000100200000000100000100200000100000000100200300400000100200300000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e

theorem valid : Carrier.Law rule 225 schedule :=
  Lift.checked (k:=224) (rs:=[14, 30, 46, 62, 78, 93, 94, 98, 103, 104, 106, 109, 111, 112, 115, 117, 118, 120, 122, 123, 124, 125, 129, 132, 139, 140, 141, 144, 145, 146, 148, 149, 152, 154, 155, 161, 163, 166, 168, 169, 170, 171, 172, 173, 174, 179, 180, 181, 185, 187, 188, 189, 191, 194, 196, 202, 203, 205, 206, 209, 213, 215, 219, 222]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 14 rule :=
  Lift.compatible (k:=224) (rs:=[14, 30, 46, 62, 78, 93, 94, 98, 103, 104, 106, 109, 111, 112, 115, 117, 118, 120, 122, 123, 124, 125, 129, 132, 139, 140, 141, 144, 145, 146, 148, 149, 152, 154, 155, 161, 163, 166, 168, 169, 170, 171, 172, 173, 174, 179, 180, 181, 185, 187, 188, 189, 191, 194, 196, 202, 203, 205, 206, 209, 213, 215, 219, 222]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 225 schedule 17682 (start 38) gridRef16x582 := runRef16x582

theorem grid : Lift.gate 225 18 38 frame split 133292
    (Carrier.stop 225 schedule gridRef16x582) = true := by decide +kernel

theorem entered : Lift.Entry rule 133292 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-34,-14,65,39⟩ 224 38 133292
    (Carrier.stop 225 schedule gridRef16x582) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 133292 ≤ 224 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 133292 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 222 [14, 30, 46, 62, 78, 93, 94, 98, 103, 104, 106, 109, 111, 112, 115, 117, 118, 120, 122, 123, 124, 125, 129, 132, 139, 140, 141, 144, 145, 146, 148, 149, 152, 154, 155, 161, 163, 166, 168, 169, 170, 171, 172, 173, 174, 179, 180, 181, 185, 187, 188, 189, 191, 194, 196, 202, 203, 205, 206, 209, 213, 215, 219, 222]

theorem transferred : RawEntry witness split 133292 frame ∧ Lift.Compatible 14 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 133292 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 133292 (Lift.period 14) = turns split :=
  Lift.order (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=133292) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (133292+i)) 1212 (-2,2) :=
  Lift.carried (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=133292) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 224 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 133292 frame ∧
      Highway (fun i => orbit v (133292+i)) (Lift.period 14) (twice frame.unit) :=
  Completion.every (B:=224) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref16x582
