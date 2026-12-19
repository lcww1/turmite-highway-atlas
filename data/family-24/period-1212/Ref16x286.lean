import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef16x286 213 0xf00000000100200300400500600700800900a00b00c00d00e00000100000100000000100200300400000100000000100200300000100200000100200300000100200000100000000100000000100200000000000100000000100000100200300000000100200300000100200000100200000000000100000000000100000100000100200300400500600000100000000100200000000100200000100200000100000000100000000100200300400500000000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e 15 "" 16384 3786
#last_grid gridRef16x286 runRef16x286

namespace Ref16x286
def rule := Lift.literal 212 [14, 30, 46, 62, 78, 93, 94, 95, 101, 102, 104, 105, 107, 110, 113, 114, 117, 118, 120, 127, 129, 131, 132, 133, 135, 136, 137, 140, 143, 147, 148, 152, 154, 155, 157, 158, 159, 162, 163, 165, 166, 168, 171, 175, 178, 182, 183, 185, 190, 191, 193, 195, 210, 211]
def split : Second.Split 14 := ⟨1,6,1,10,6,13,rfl,rfl,rfl⟩
def frame : Frame := ⟨(21,-9),.east⟩
def schedule := 0xf00000000100200300400500600700800900a00b00c00d00e00000100000100000000100200300400000100000000100200300000100200000100200300000100200000100000000100000000100200000000000100000000100000100200300000000100200300000100200000100200000000000100000000000100000100000100200300400500600000100000000100200000000100200000100200000100000000100000000100200300400500000000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e

theorem valid : Carrier.Law rule 213 schedule :=
  Lift.checked (k:=212) (rs:=[14, 30, 46, 62, 78, 93, 94, 95, 101, 102, 104, 105, 107, 110, 113, 114, 117, 118, 120, 127, 129, 131, 132, 133, 135, 136, 137, 140, 143, 147, 148, 152, 154, 155, 157, 158, 159, 162, 163, 165, 166, 168, 171, 175, 178, 182, 183, 185, 190, 191, 193, 195, 210, 211]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 14 rule :=
  Lift.compatible (k:=212) (rs:=[14, 30, 46, 62, 78, 93, 94, 95, 101, 102, 104, 105, 107, 110, 113, 114, 117, 118, 120, 127, 129, 131, 132, 133, 135, 136, 137, 140, 143, 147, 148, 152, 154, 155, 157, 158, 159, 162, 163, 165, 166, 168, 171, 175, 178, 182, 183, 185, 190, 191, 193, 195, 210, 211]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 213 schedule 3786 (start 15) gridRef16x286 := runRef16x286

theorem grid : Lift.gate 213 18 15 frame split 40226
    (Carrier.stop 213 schedule gridRef16x286) = true := by decide +kernel

theorem entered : Lift.Entry rule 40226 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-11,-15,34,27⟩ 212 15 40226
    (Carrier.stop 213 schedule gridRef16x286) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 40226 ≤ 212 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 40226 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 211 [14, 30, 46, 62, 78, 93, 94, 95, 101, 102, 104, 105, 107, 110, 113, 114, 117, 118, 120, 127, 129, 131, 132, 133, 135, 136, 137, 140, 143, 147, 148, 152, 154, 155, 157, 158, 159, 162, 163, 165, 166, 168, 171, 175, 178, 182, 183, 185, 190, 191, 193, 195, 210, 211]

theorem transferred : RawEntry witness split 40226 frame ∧ Lift.Compatible 14 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 40226 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 40226 (Lift.period 14) = turns split :=
  Lift.order (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=40226) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (40226+i)) 1212 (2,-2) :=
  Lift.carried (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=40226) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 212 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 40226 frame ∧
      Highway (fun i => orbit v (40226+i)) (Lift.period 14) (twice frame.unit) :=
  Completion.every (B:=212) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref16x286
