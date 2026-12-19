import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef16x091 190 0xf01001101201301400000100200300400500600700800900a00b00c00d00e00000100200300400000100200300400000100000000100000100000100200300000000000000100200000100200300000000000100200300400500000100000100200000000000000000100200300000000000000000000000000000100200300000100200000100200300000000000000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e 12 "" 16384 2860
#last_grid gridRef16x091 runRef16x091

namespace Ref16x091
def rule := Lift.literal 189 [14, 30, 46, 62, 78, 93, 94, 95, 96, 97, 101, 104, 108, 109, 110, 111, 112, 113, 114, 115, 116, 120, 121, 122, 123, 124, 127, 129, 135, 136, 137, 141, 144, 145, 146, 147, 151, 153, 155, 156, 158, 163, 168, 183]
def split : Second.Split 14 := ⟨0,6,1,11,6,13,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-3,-20),.south⟩
def schedule := 0xf01001101201301400000100200300400500600700800900a00b00c00d00e00000100200300400000100200300400000100000000100000100000100200300000000000000100200000100200300000000000100200300400500000100000100200000000000000000100200300000000000000000000000000000100200300000100200000100200300000000000000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e

theorem valid : Carrier.Law rule 190 schedule :=
  Lift.checked (k:=189) (rs:=[14, 30, 46, 62, 78, 93, 94, 95, 96, 97, 101, 104, 108, 109, 110, 111, 112, 113, 114, 115, 116, 120, 121, 122, 123, 124, 127, 129, 135, 136, 137, 141, 144, 145, 146, 147, 151, 153, 155, 156, 158, 163, 168, 183]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 14 rule :=
  Lift.compatible (k:=189) (rs:=[14, 30, 46, 62, 78, 93, 94, 95, 96, 97, 101, 104, 108, 109, 110, 111, 112, 113, 114, 115, 116, 120, 121, 122, 123, 124, 127, 129, 135, 136, 137, 141, 144, 145, 146, 147, 151, 153, 155, 156, 158, 163, 168, 183]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 190 schedule 2860 (start 12) gridRef16x091 := runRef16x091

theorem grid : Lift.gate 190 13 12 frame split 32141
    (Carrier.stop 190 schedule gridRef16x091) = true := by decide +kernel

theorem entered : Lift.Entry rule 32141 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-8,-21,29,30⟩ 189 12 32141
    (Carrier.stop 190 schedule gridRef16x091) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 32141 ≤ 189 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 32141 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 168 [14, 30, 46, 62, 78, 93, 94, 95, 96, 97, 101, 104, 108, 109, 110, 111, 112, 113, 114, 115, 116, 120, 121, 122, 123, 124, 127, 129, 135, 136, 137, 141, 144, 145, 146, 147, 151, 153, 155, 156, 158, 163, 168]

theorem transferred : RawEntry witness split 32141 frame ∧ Lift.Compatible 14 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 32141 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 32141 (Lift.period 14) = turns split :=
  Lift.order (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=32141) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (32141+i)) 1212 (-2,-2) :=
  Lift.carried (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=32141) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 189 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 32141 frame ∧
      Highway (fun i => orbit v (32141+i)) (Lift.period 14) (twice frame.unit) :=
  Completion.every (B:=189) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref16x091
