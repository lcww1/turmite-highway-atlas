import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef16x299 175 0xf01000000000100200000000100000000100000000100000100200300400000100000100000000100000100000000100200000000100000100000000000100000100000000000000100200300400000000000100000000000000000000000100000000000100200000000100000000100000100000100200000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e 23 "" 16384 5714
#last_grid gridRef16x299 runRef16x299

namespace Ref16x299
def rule := Lift.literal 174 [14, 30, 46, 62, 78, 93, 94, 97, 99, 101, 102, 104, 105, 108, 109, 110, 112, 113, 114, 115, 116, 117, 118, 120, 121, 122, 127, 128, 129, 130, 132, 134, 135, 136, 138, 140, 141, 144, 145, 147, 149, 150, 152, 154, 159, 161, 162, 164, 165, 167, 168, 171, 172]
def split : Second.Split 14 := ⟨1,6,14,10,6,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-15,-6),.south⟩
def schedule := 0xf01000000000100200000000100000000100000000100000100200300400000100000100000000100000100000000100200000000100000100000000000100000100000000000000100200300400000000000100000000000000000000000100000000000100200000000100000000100000100000100200000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e

theorem valid : Carrier.Law rule 175 schedule :=
  Lift.checked (k:=174) (rs:=[14, 30, 46, 62, 78, 93, 94, 97, 99, 101, 102, 104, 105, 108, 109, 110, 112, 113, 114, 115, 116, 117, 118, 120, 121, 122, 127, 128, 129, 130, 132, 134, 135, 136, 138, 140, 141, 144, 145, 147, 149, 150, 152, 154, 159, 161, 162, 164, 165, 167, 168, 171, 172]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 14 rule :=
  Lift.compatible (k:=174) (rs:=[14, 30, 46, 62, 78, 93, 94, 97, 99, 101, 102, 104, 105, 108, 109, 110, 112, 113, 114, 115, 116, 117, 118, 120, 121, 122, 127, 128, 129, 130, 132, 134, 135, 136, 138, 140, 141, 144, 145, 147, 149, 150, 152, 154, 159, 161, 162, 164, 165, 167, 168, 171, 172]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 175 schedule 5714 (start 23) gridRef16x299 := runRef16x299

theorem grid : Lift.gate 175 24 23 frame split 49385
    (Carrier.stop 175 schedule gridRef16x299) = true := by decide +kernel

theorem entered : Lift.Entry rule 49385 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-19,-18,33,35⟩ 174 23 49385
    (Carrier.stop 175 schedule gridRef16x299) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 49385 ≤ 174 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 49385 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 172 [14, 30, 46, 62, 78, 93, 94, 97, 99, 101, 102, 104, 105, 108, 109, 110, 112, 113, 114, 115, 116, 117, 118, 120, 121, 122, 127, 128, 129, 130, 132, 134, 135, 136, 138, 140, 141, 144, 145, 147, 149, 150, 152, 154, 159, 161, 162, 164, 165, 167, 168, 171, 172]

theorem transferred : RawEntry witness split 49385 frame ∧ Lift.Compatible 14 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 49385 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 49385 (Lift.period 14) = turns split :=
  Lift.order (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=49385) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (49385+i)) 1212 (-2,-2) :=
  Lift.carried (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=49385) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 174 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 49385 frame ∧
      Highway (fun i => orbit v (49385+i)) (Lift.period 14) (twice frame.unit) :=
  Completion.every (B:=174) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref16x299
