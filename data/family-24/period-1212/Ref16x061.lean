import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef16x061 186 0xf01001100000100200300400500600700800900a00b00c00d00e00f00000100200300000100200300400000100000000100200000000100000000100200000000000100200300400000000000100200300400500000100000100200000000000000000100200300000000000000000000000000000100200300000100200000100200300000000000000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e 11 "" 16384 3606
#last_grid gridRef16x061 runRef16x061

namespace Ref16x061
def rule := Lift.literal 185 [14, 30, 46, 62, 78, 93, 94, 95, 96, 97, 101, 104, 108, 109, 110, 111, 112, 113, 114, 115, 116, 120, 121, 122, 123, 124, 127, 129, 135, 136, 137, 142, 143, 144, 147, 148, 150, 151, 154, 155, 157, 162, 166, 182]
def split : Second.Split 14 := ⟨0,4,1,11,8,13,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-3,-20),.south⟩
def schedule := 0xf01001100000100200300400500600700800900a00b00c00d00e00f00000100200300000100200300400000100000000100200000000100000000100200000000000100200300400000000000100200300400500000100000100200000000000000000100200300000000000000000000000000000100200300000100200000100200300000000000000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e

theorem valid : Carrier.Law rule 186 schedule :=
  Lift.checked (k:=185) (rs:=[14, 30, 46, 62, 78, 93, 94, 95, 96, 97, 101, 104, 108, 109, 110, 111, 112, 113, 114, 115, 116, 120, 121, 122, 123, 124, 127, 129, 135, 136, 137, 142, 143, 144, 147, 148, 150, 151, 154, 155, 157, 162, 166, 182]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 14 rule :=
  Lift.compatible (k:=185) (rs:=[14, 30, 46, 62, 78, 93, 94, 95, 96, 97, 101, 104, 108, 109, 110, 111, 112, 113, 114, 115, 116, 120, 121, 122, 123, 124, 127, 129, 135, 136, 137, 142, 143, 144, 147, 148, 150, 151, 154, 155, 157, 162, 166, 182]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 186 schedule 3606 (start 11) gridRef16x061 := runRef16x061

theorem grid : Lift.gate 186 13 11 frame split 38133
    (Carrier.stop 186 schedule gridRef16x061) = true := by decide +kernel

theorem entered : Lift.Entry rule 38133 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-7,-21,30,35⟩ 185 11 38133
    (Carrier.stop 186 schedule gridRef16x061) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 38133 ≤ 185 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 38133 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 167 [14, 30, 46, 62, 78, 93, 94, 95, 96, 97, 101, 104, 108, 109, 110, 111, 112, 113, 114, 115, 116, 120, 121, 122, 123, 124, 127, 129, 135, 136, 137, 142, 143, 144, 147, 148, 150, 151, 154, 155, 157, 162, 166]

theorem transferred : RawEntry witness split 38133 frame ∧ Lift.Compatible 14 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 38133 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 38133 (Lift.period 14) = turns split :=
  Lift.order (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=38133) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (38133+i)) 1212 (-2,-2) :=
  Lift.carried (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=38133) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 185 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 38133 frame ∧
      Highway (fun i => orbit v (38133+i)) (Lift.period 14) (twice frame.unit) :=
  Completion.every (B:=185) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref16x061
