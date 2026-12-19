import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef16x133 190 0xf00000000100000100000000000100000000100000000100200300000100200000000100200300000000100000000000000000000100200300000100200300400000000000100000000000100200300000000000000000100000000000100200000100000100000100200000100000100000100200000000000100000100000100200300000000100200300000100000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e 28 "" 16384 4391
#last_grid gridRef16x133 runRef16x133

namespace Ref16x133
def rule := Lift.literal 189 [14, 30, 46, 62, 78, 94, 96, 100, 101, 105, 107, 109, 110, 111, 114, 116, 118, 121, 123, 125, 128, 129, 130, 132, 133, 134, 135, 136, 140, 141, 142, 144, 145, 146, 151, 155, 156, 157, 158, 159, 160, 162, 163, 167, 168, 171, 175, 176, 178, 179, 181, 182, 183, 185, 187, 188]
def split : Second.Split 14 := ⟨11,4,1,0,8,13,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-14,-15),.south⟩
def schedule := 0xf00000000100000100000000000100000000100000000100200300000100200000000100200300000000100000000000000000000100200300000100200300400000000000100000000000100200300000000000000000100000000000100200000100000100000100200000100000100000100200000000000100000100000100200300000000100200300000100000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e

theorem valid : Carrier.Law rule 190 schedule :=
  Lift.checked (k:=189) (rs:=[14, 30, 46, 62, 78, 94, 96, 100, 101, 105, 107, 109, 110, 111, 114, 116, 118, 121, 123, 125, 128, 129, 130, 132, 133, 134, 135, 136, 140, 141, 142, 144, 145, 146, 151, 155, 156, 157, 158, 159, 160, 162, 163, 167, 168, 171, 175, 176, 178, 179, 181, 182, 183, 185, 187, 188]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 14 rule :=
  Lift.compatible (k:=189) (rs:=[14, 30, 46, 62, 78, 94, 96, 100, 101, 105, 107, 109, 110, 111, 114, 116, 118, 121, 123, 125, 128, 129, 130, 132, 133, 134, 135, 136, 140, 141, 142, 144, 145, 146, 151, 155, 156, 157, 158, 159, 160, 162, 163, 167, 168, 171, 175, 176, 178, 179, 181, 182, 183, 185, 187, 188]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 190 schedule 4391 (start 28) gridRef16x133 := runRef16x133

theorem grid : Lift.gate 190 13 28 frame split 50239
    (Carrier.stop 190 schedule gridRef16x133) = true := by decide +kernel

theorem entered : Lift.Entry rule 50239 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-24,-16,37,41⟩ 189 28 50239
    (Carrier.stop 190 schedule gridRef16x133) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 50239 ≤ 189 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 50239 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 188 [14, 30, 46, 62, 78, 94, 96, 100, 101, 105, 107, 109, 110, 111, 114, 116, 118, 121, 123, 125, 128, 129, 130, 132, 133, 134, 135, 136, 140, 141, 142, 144, 145, 146, 151, 155, 156, 157, 158, 159, 160, 162, 163, 167, 168, 171, 175, 176, 178, 179, 181, 182, 183, 185, 187, 188]

theorem transferred : RawEntry witness split 50239 frame ∧ Lift.Compatible 14 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 50239 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 50239 (Lift.period 14) = turns split :=
  Lift.order (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=50239) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (50239+i)) 1212 (-2,-2) :=
  Lift.carried (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=50239) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 189 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 50239 frame ∧
      Highway (fun i => orbit v (50239+i)) (Lift.period 14) (twice frame.unit) :=
  Completion.every (B:=189) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref16x133
