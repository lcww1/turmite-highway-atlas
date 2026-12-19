import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef16x913 211 0xf00000100200300000000000100200000000100000000000100200300000000000000000100000100000100000100000100000100000000000100000000000000000100000100000100200300400500000000100000100000100000000100000000000000100200300400500600000000000100200300400500000100000100200000000000000000100200300000000000000000000000000000100200300000100200000100200300000000000000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e 18 "" 16384 5075
#last_grid gridRef16x913 runRef16x913

namespace Ref16x913
def rule := Lift.literal 210 [14, 30, 46, 62, 78, 93, 94, 95, 96, 97, 101, 104, 108, 109, 110, 111, 112, 113, 114, 115, 116, 120, 121, 122, 123, 124, 127, 129, 135, 136, 137, 144, 145, 146, 147, 149, 150, 152, 154, 156, 157, 163, 165, 167, 168, 169, 170, 171, 173, 174, 175, 177, 179, 181, 183, 185, 187, 188, 189, 190, 191, 195, 196, 197, 199, 200, 203, 204, 205, 209]
def split : Second.Split 14 := ⟨4,8,13,7,4,1,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-2,-19),.south⟩
def schedule := 0xf00000100200300000000000100200000000100000000000100200300000000000000000100000100000100000100000100000100000000000100000000000000000100000100000100200300400500000000100000100000100000000100000000000000100200300400500600000000000100200300400500000100000100200000000000000000100200300000000000000000000000000000100200300000100200000100200300000000000000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e

theorem valid : Carrier.Law rule 211 schedule :=
  Lift.checked (k:=210) (rs:=[14, 30, 46, 62, 78, 93, 94, 95, 96, 97, 101, 104, 108, 109, 110, 111, 112, 113, 114, 115, 116, 120, 121, 122, 123, 124, 127, 129, 135, 136, 137, 144, 145, 146, 147, 149, 150, 152, 154, 156, 157, 163, 165, 167, 168, 169, 170, 171, 173, 174, 175, 177, 179, 181, 183, 185, 187, 188, 189, 190, 191, 195, 196, 197, 199, 200, 203, 204, 205, 209]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 14 rule :=
  Lift.compatible (k:=210) (rs:=[14, 30, 46, 62, 78, 93, 94, 95, 96, 97, 101, 104, 108, 109, 110, 111, 112, 113, 114, 115, 116, 120, 121, 122, 123, 124, 127, 129, 135, 136, 137, 144, 145, 146, 147, 149, 150, 152, 154, 156, 157, 163, 165, 167, 168, 169, 170, 171, 173, 174, 175, 177, 179, 181, 183, 185, 187, 188, 189, 190, 191, 195, 196, 197, 199, 200, 203, 204, 205, 209]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 211 schedule 5075 (start 18) gridRef16x913 := runRef16x913

theorem grid : Lift.gate 211 13 18 frame split 44359
    (Carrier.stop 211 schedule gridRef16x913) = true := by decide +kernel

theorem entered : Lift.Entry rule 44359 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-14,-20,35,34⟩ 210 18 44359
    (Carrier.stop 211 schedule gridRef16x913) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 44359 ≤ 210 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 44359 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 209 [14, 30, 46, 62, 78, 93, 94, 95, 96, 97, 101, 104, 108, 109, 110, 111, 112, 113, 114, 115, 116, 120, 121, 122, 123, 124, 127, 129, 135, 136, 137, 144, 145, 146, 147, 149, 150, 152, 154, 156, 157, 163, 165, 167, 168, 169, 170, 171, 173, 174, 175, 177, 179, 181, 183, 185, 187, 188, 189, 190, 191, 195, 196, 197, 199, 200, 203, 204, 205, 209]

theorem transferred : RawEntry witness split 44359 frame ∧ Lift.Compatible 14 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 44359 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 44359 (Lift.period 14) = turns split :=
  Lift.order (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=44359) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (44359+i)) 1212 (-2,-2) :=
  Lift.carried (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=44359) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 210 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 44359 frame ∧
      Highway (fun i => orbit v (44359+i)) (Lift.period 14) (twice frame.unit) :=
  Completion.every (B:=210) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref16x913
