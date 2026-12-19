import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef16x825 189 0xf01000000000000000100000100200000000000000000000000100000000100000000100200300000000000000000100000000000000000100200300000000100000100200300400500600700000100000100000000100000000000000100200300400000000000100000000000000000000000100000000000100200000000100000000100000100000100200000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e 27 "" 16384 5528
#last_grid gridRef16x825 runRef16x825

namespace Ref16x825
def rule := Lift.literal 188 [14, 30, 46, 62, 78, 93, 94, 97, 99, 101, 102, 104, 105, 108, 109, 110, 112, 113, 114, 115, 116, 117, 118, 120, 121, 122, 127, 128, 129, 130, 132, 133, 135, 137, 145, 147, 148, 152, 153, 154, 155, 156, 158, 159, 160, 161, 162, 166, 167, 169, 170, 172, 173, 174, 175, 176, 177, 178, 181, 183, 184, 185, 186]
def split : Second.Split 14 := ⟨7,9,14,4,3,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-21,-12),.south⟩
def schedule := 0xf01000000000000000100000100200000000000000000000000100000000100000000100200300000000000000000100000000000000000100200300000000100000100200300400500600700000100000100000000100000000000000100200300400000000000100000000000000000000000100000000000100200000000100000000100000100000100200000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e

theorem valid : Carrier.Law rule 189 schedule :=
  Lift.checked (k:=188) (rs:=[14, 30, 46, 62, 78, 93, 94, 97, 99, 101, 102, 104, 105, 108, 109, 110, 112, 113, 114, 115, 116, 117, 118, 120, 121, 122, 127, 128, 129, 130, 132, 133, 135, 137, 145, 147, 148, 152, 153, 154, 155, 156, 158, 159, 160, 161, 162, 166, 167, 169, 170, 172, 173, 174, 175, 176, 177, 178, 181, 183, 184, 185, 186]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 14 rule :=
  Lift.compatible (k:=188) (rs:=[14, 30, 46, 62, 78, 93, 94, 97, 99, 101, 102, 104, 105, 108, 109, 110, 112, 113, 114, 115, 116, 117, 118, 120, 121, 122, 127, 128, 129, 130, 132, 133, 135, 137, 145, 147, 148, 152, 153, 154, 155, 156, 158, 159, 160, 161, 162, 166, 167, 169, 170, 172, 173, 174, 175, 176, 177, 178, 181, 183, 184, 185, 186]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 189 schedule 5528 (start 27) gridRef16x825 := runRef16x825

theorem grid : Lift.gate 189 17 27 frame split 49601
    (Carrier.stop 189 schedule gridRef16x825) = true := by decide +kernel

theorem entered : Lift.Entry rule 49601 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-23,-17,36,34⟩ 188 27 49601
    (Carrier.stop 189 schedule gridRef16x825) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 49601 ≤ 188 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 49601 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 186 [14, 30, 46, 62, 78, 93, 94, 97, 99, 101, 102, 104, 105, 108, 109, 110, 112, 113, 114, 115, 116, 117, 118, 120, 121, 122, 127, 128, 129, 130, 132, 133, 135, 137, 145, 147, 148, 152, 153, 154, 155, 156, 158, 159, 160, 161, 162, 166, 167, 169, 170, 172, 173, 174, 175, 176, 177, 178, 181, 183, 184, 185, 186]

theorem transferred : RawEntry witness split 49601 frame ∧ Lift.Compatible 14 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 49601 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 49601 (Lift.period 14) = turns split :=
  Lift.order (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=49601) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (49601+i)) 1212 (-2,-2) :=
  Lift.carried (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=49601) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 188 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 49601 frame ∧
      Highway (fun i => orbit v (49601+i)) (Lift.period 14) (twice frame.unit) :=
  Completion.every (B:=188) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref16x825
