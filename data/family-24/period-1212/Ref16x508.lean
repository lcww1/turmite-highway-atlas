import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef16x508 216 0xf01001101200000000000100200000100000100200300400000100200000000000100000000100200300400000100200300000000000000000100000000100200000000000100000000100000100000000100200000000000100000000100000100200300000000100200300000100200000100200000000000100000000000100000100000100200300400500600000100000000100200000000100200000100200000100000000100000000100200300400500000000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e 11 "" 16384 2382
#last_grid gridRef16x508 runRef16x508

namespace Ref16x508
def rule := Lift.literal 215 [14, 30, 46, 62, 78, 93, 94, 95, 101, 102, 104, 105, 107, 110, 113, 114, 117, 118, 120, 127, 129, 131, 132, 133, 135, 136, 137, 140, 143, 147, 148, 152, 154, 155, 157, 158, 159, 162, 163, 165, 167, 168, 170, 171, 172, 175, 176, 178, 179, 180, 181, 182, 186, 191, 192, 194, 195, 196, 199, 204, 206, 209, 210, 211]
def split : Second.Split 14 := ⟨9,5,1,2,7,13,rfl,rfl,rfl⟩
def frame : Frame := ⟨(21,-9),.east⟩
def schedule := 0xf01001101200000000000100200000100000100200300400000100200000000000100000000100200300400000100200300000000000000000100000000100200000000000100000000100000100000000100200000000000100000000100000100200300000000100200300000100200000100200000000000100000000000100000100000100200300400500600000100000000100200000000100200000100200000100000000100000000100200300400500000000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e

theorem valid : Carrier.Law rule 216 schedule :=
  Lift.checked (k:=215) (rs:=[14, 30, 46, 62, 78, 93, 94, 95, 101, 102, 104, 105, 107, 110, 113, 114, 117, 118, 120, 127, 129, 131, 132, 133, 135, 136, 137, 140, 143, 147, 148, 152, 154, 155, 157, 158, 159, 162, 163, 165, 167, 168, 170, 171, 172, 175, 176, 178, 179, 180, 181, 182, 186, 191, 192, 194, 195, 196, 199, 204, 206, 209, 210, 211]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 14 rule :=
  Lift.compatible (k:=215) (rs:=[14, 30, 46, 62, 78, 93, 94, 95, 101, 102, 104, 105, 107, 110, 113, 114, 117, 118, 120, 127, 129, 131, 132, 133, 135, 136, 137, 140, 143, 147, 148, 152, 154, 155, 157, 158, 159, 162, 163, 165, 167, 168, 170, 171, 172, 175, 176, 178, 179, 180, 181, 182, 186, 191, 192, 194, 195, 196, 199, 204, 206, 209, 210, 211]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 216 schedule 2382 (start 11) gridRef16x508 := runRef16x508

theorem grid : Lift.gate 216 16 11 frame split 29678
    (Carrier.stop 216 schedule gridRef16x508) = true := by decide +kernel

theorem entered : Lift.Entry rule 29678 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-7,-13,32,28⟩ 215 11 29678
    (Carrier.stop 216 schedule gridRef16x508) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 29678 ≤ 215 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 29678 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 211 [14, 30, 46, 62, 78, 93, 94, 95, 101, 102, 104, 105, 107, 110, 113, 114, 117, 118, 120, 127, 129, 131, 132, 133, 135, 136, 137, 140, 143, 147, 148, 152, 154, 155, 157, 158, 159, 162, 163, 165, 167, 168, 170, 171, 172, 175, 176, 178, 179, 180, 181, 182, 186, 191, 192, 194, 195, 196, 199, 204, 206, 209, 210, 211]

theorem transferred : RawEntry witness split 29678 frame ∧ Lift.Compatible 14 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 29678 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 29678 (Lift.period 14) = turns split :=
  Lift.order (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=29678) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (29678+i)) 1212 (2,-2) :=
  Lift.carried (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=29678) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 215 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 29678 frame ∧
      Highway (fun i => orbit v (29678+i)) (Lift.period 14) (twice frame.unit) :=
  Completion.every (B:=215) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref16x508
