import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef16x870 198 0xf01001101201301400000100000100000100000100000100000100200000100000100000100200000000000100200000100000100200000000100200000000100200000100200000100200300000000000100200000100200300400000000100200300000100000000000100200300400000000000100000000000000000000000100000000000100200000000100000000100000100000100200000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e 27 "" 16384 5202
#last_grid gridRef16x870 runRef16x870

namespace Ref16x870
def rule := Lift.literal 197 [14, 30, 46, 62, 78, 93, 94, 97, 99, 101, 102, 104, 105, 108, 109, 110, 112, 113, 114, 115, 116, 117, 118, 120, 121, 122, 127, 128, 129, 131, 135, 136, 141, 144, 145, 146, 150, 153, 156, 157, 160, 161, 164, 166, 169, 170, 171, 174, 176, 178, 181, 183, 185, 187, 189, 191]
def split : Second.Split 14 := ⟨7,6,14,4,6,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-15,-6),.south⟩
def schedule := 0xf01001101201301400000100000100000100000100000100000100200000100000100000100200000000000100200000100000100200000000100200000000100200000100200000100200300000000000100200000100200300400000000100200300000100000000000100200300400000000000100000000000000000000000100000000000100200000000100000000100000100000100200000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e

theorem valid : Carrier.Law rule 198 schedule :=
  Lift.checked (k:=197) (rs:=[14, 30, 46, 62, 78, 93, 94, 97, 99, 101, 102, 104, 105, 108, 109, 110, 112, 113, 114, 115, 116, 117, 118, 120, 121, 122, 127, 128, 129, 131, 135, 136, 141, 144, 145, 146, 150, 153, 156, 157, 160, 161, 164, 166, 169, 170, 171, 174, 176, 178, 181, 183, 185, 187, 189, 191]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 14 rule :=
  Lift.compatible (k:=197) (rs:=[14, 30, 46, 62, 78, 93, 94, 97, 99, 101, 102, 104, 105, 108, 109, 110, 112, 113, 114, 115, 116, 117, 118, 120, 121, 122, 127, 128, 129, 131, 135, 136, 141, 144, 145, 146, 150, 153, 156, 157, 160, 161, 164, 166, 169, 170, 171, 174, 176, 178, 181, 183, 185, 187, 189, 191]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 198 schedule 5202 (start 27) gridRef16x870 := runRef16x870

theorem grid : Lift.gate 198 20 27 frame split 51001
    (Carrier.stop 198 schedule gridRef16x870) = true := by decide +kernel

theorem entered : Lift.Entry rule 51001 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-23,-14,44,33⟩ 197 27 51001
    (Carrier.stop 198 schedule gridRef16x870) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 51001 ≤ 197 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 51001 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 191 [14, 30, 46, 62, 78, 93, 94, 97, 99, 101, 102, 104, 105, 108, 109, 110, 112, 113, 114, 115, 116, 117, 118, 120, 121, 122, 127, 128, 129, 131, 135, 136, 141, 144, 145, 146, 150, 153, 156, 157, 160, 161, 164, 166, 169, 170, 171, 174, 176, 178, 181, 183, 185, 187, 189, 191]

theorem transferred : RawEntry witness split 51001 frame ∧ Lift.Compatible 14 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 51001 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 51001 (Lift.period 14) = turns split :=
  Lift.order (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=51001) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (51001+i)) 1212 (-2,-2) :=
  Lift.carried (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=51001) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 197 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 51001 frame ∧
      Highway (fun i => orbit v (51001+i)) (Lift.period 14) (twice frame.unit) :=
  Completion.every (B:=197) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref16x870
