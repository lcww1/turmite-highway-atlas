import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef16x765 168 0xf01000000000100000100200300000000000000000100000000000100000000000000000000000000100200300000000100200300400000100200000100200000100200300000000000000100200000100200000000100200300400500600000100200300400000000000000000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e 17 "" 16384 2541
#last_grid gridRef16x765 runRef16x765

namespace Ref16x765
def rule := Lift.literal 167 [14, 30, 46, 62, 78, 94, 95, 96, 97, 98, 99, 104, 111, 112, 115, 118, 119, 120, 121, 125, 128, 131, 136, 137, 141, 142, 143, 144, 145, 146, 147, 148, 150, 151, 152, 154, 155, 156, 157, 158, 162, 164, 165]
def split : Second.Split 14 := ⟨3,12,0,8,0,14,rfl,rfl,rfl⟩
def frame : Frame := ⟨(16,-2),.east⟩
def schedule := 0xf01000000000100000100200300000000000000000100000000000100000000000000000000000000100200300000000100200300400000100200000100200000100200300000000000000100200000100200000000100200300400500600000100200300400000000000000000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e

theorem valid : Carrier.Law rule 168 schedule :=
  Lift.checked (k:=167) (rs:=[14, 30, 46, 62, 78, 94, 95, 96, 97, 98, 99, 104, 111, 112, 115, 118, 119, 120, 121, 125, 128, 131, 136, 137, 141, 142, 143, 144, 145, 146, 147, 148, 150, 151, 152, 154, 155, 156, 157, 158, 162, 164, 165]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 14 rule :=
  Lift.compatible (k:=167) (rs:=[14, 30, 46, 62, 78, 94, 95, 96, 97, 98, 99, 104, 111, 112, 115, 118, 119, 120, 121, 125, 128, 131, 136, 137, 141, 142, 143, 144, 145, 146, 147, 148, 150, 151, 152, 154, 155, 156, 157, 158, 162, 164, 165]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 168 schedule 2541 (start 17) gridRef16x765 := runRef16x765

theorem grid : Lift.gate 168 19 17 frame split 32632
    (Carrier.stop 168 schedule gridRef16x765) = true := by decide +kernel

theorem entered : Lift.Entry rule 32632 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-13,-9,31,28⟩ 167 17 32632
    (Carrier.stop 168 schedule gridRef16x765) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 32632 ≤ 167 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 32632 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 165 [14, 30, 46, 62, 78, 94, 95, 96, 97, 98, 99, 104, 111, 112, 115, 118, 119, 120, 121, 125, 128, 131, 136, 137, 141, 142, 143, 144, 145, 146, 147, 148, 150, 151, 152, 154, 155, 156, 157, 158, 162, 164, 165]

theorem transferred : RawEntry witness split 32632 frame ∧ Lift.Compatible 14 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 32632 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 32632 (Lift.period 14) = turns split :=
  Lift.order (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=32632) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (32632+i)) 1212 (2,-2) :=
  Lift.carried (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=32632) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 167 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 32632 frame ∧
      Highway (fun i => orbit v (32632+i)) (Lift.period 14) (twice frame.unit) :=
  Completion.every (B:=167) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref16x765
