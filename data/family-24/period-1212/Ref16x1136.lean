import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef16x1136 221 0xf00000100000000100200300400500000100200000000100200300000000000100200300400000100200300400000100000100000100000000000100200000100000100000000100200300400500600000100000000100000100000100200300400500600700800900000100200300000100000100000000000100000000000000000100000000100200300400500600000100200300000000000100200300000100200000100200300400500000000100200300400500600000000000000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e 18 "" 16384 6616
#last_grid gridRef16x1136 runRef16x1136

namespace Ref16x1136
def rule := Lift.literal 220 [14, 30, 46, 62, 78, 93, 94, 95, 96, 97, 104, 105, 111, 114, 118, 119, 120, 124, 131, 132, 134, 135, 136, 137, 138, 140, 141, 142, 144, 146, 150, 160, 162, 164, 165, 167, 174, 175, 177, 179, 182, 183, 184, 186, 188, 190, 195, 200, 201, 202, 206, 207, 210, 216, 217, 219]
def split : Second.Split 14 := ⟨5,10,11,6,2,3,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-5,-22),.south⟩
def schedule := 0xf00000100000000100200300400500000100200000000100200300000000000100200300400000100200300400000100000100000100000000000100200000100000100000000100200300400500600000100000000100000100000100200300400500600700800900000100200300000100000100000000000100000000000000000100000000100200300400500600000100200300000000000100200300000100200000100200300400500000000100200300400500600000000000000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e

theorem valid : Carrier.Law rule 221 schedule :=
  Lift.checked (k:=220) (rs:=[14, 30, 46, 62, 78, 93, 94, 95, 96, 97, 104, 105, 111, 114, 118, 119, 120, 124, 131, 132, 134, 135, 136, 137, 138, 140, 141, 142, 144, 146, 150, 160, 162, 164, 165, 167, 174, 175, 177, 179, 182, 183, 184, 186, 188, 190, 195, 200, 201, 202, 206, 207, 210, 216, 217, 219]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 14 rule :=
  Lift.compatible (k:=220) (rs:=[14, 30, 46, 62, 78, 93, 94, 95, 96, 97, 104, 105, 111, 114, 118, 119, 120, 124, 131, 132, 134, 135, 136, 137, 138, 140, 141, 142, 144, 146, 150, 160, 162, 164, 165, 167, 174, 175, 177, 179, 182, 183, 184, 186, 188, 190, 195, 200, 201, 202, 206, 207, 210, 216, 217, 219]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 221 schedule 6616 (start 18) gridRef16x1136 := runRef16x1136

theorem grid : Lift.gate 221 13 18 frame split 60513
    (Carrier.stop 221 schedule gridRef16x1136) = true := by decide +kernel

theorem entered : Lift.Entry rule 60513 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-14,-23,42,34⟩ 220 18 60513
    (Carrier.stop 221 schedule gridRef16x1136) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 60513 ≤ 220 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 60513 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 219 [14, 30, 46, 62, 78, 93, 94, 95, 96, 97, 104, 105, 111, 114, 118, 119, 120, 124, 131, 132, 134, 135, 136, 137, 138, 140, 141, 142, 144, 146, 150, 160, 162, 164, 165, 167, 174, 175, 177, 179, 182, 183, 184, 186, 188, 190, 195, 200, 201, 202, 206, 207, 210, 216, 217, 219]

theorem transferred : RawEntry witness split 60513 frame ∧ Lift.Compatible 14 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 60513 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 60513 (Lift.period 14) = turns split :=
  Lift.order (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=60513) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (60513+i)) 1212 (-2,-2) :=
  Lift.carried (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=60513) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 220 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 60513 frame ∧
      Highway (fun i => orbit v (60513+i)) (Lift.period 14) (twice frame.unit) :=
  Completion.every (B:=220) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref16x1136
