import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef16x058 203 0xf00000100200300400500000000100200300000100000100000100200000000000100000000000100200300000000000100200000100200300400000000100200000000000100000000100000100200300000000100200300000100200000100200000000000100000000000100000100000100200300400500600000100000000100200000000100200000100200000100000000100000000100200300400500000000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e 17 "" 16384 2877
#last_grid gridRef16x058 runRef16x058

namespace Ref16x058
def rule := Lift.literal 202 [14, 30, 46, 62, 78, 93, 94, 95, 101, 102, 104, 105, 107, 110, 113, 114, 117, 118, 120, 127, 129, 131, 132, 133, 135, 136, 137, 140, 143, 147, 148, 152, 154, 155, 157, 158, 159, 162, 163, 168, 171, 172, 173, 177, 178, 179, 181, 182, 183, 186, 188, 190, 194, 195, 201]
def split : Second.Split 14 := ⟨0,3,13,11,9,1,rfl,rfl,rfl⟩
def frame : Frame := ⟨(22,-10),.east⟩
def schedule := 0xf00000100200300400500000000100200300000100000100000100200000000000100000000000100200300000000000100200000100200300400000000100200000000000100000000100000100200300000000100200300000100200000100200000000000100000000000100000100000100200300400500600000100000000100200000000100200000100200000100000000100000000100200300400500000000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e

theorem valid : Carrier.Law rule 203 schedule :=
  Lift.checked (k:=202) (rs:=[14, 30, 46, 62, 78, 93, 94, 95, 101, 102, 104, 105, 107, 110, 113, 114, 117, 118, 120, 127, 129, 131, 132, 133, 135, 136, 137, 140, 143, 147, 148, 152, 154, 155, 157, 158, 159, 162, 163, 168, 171, 172, 173, 177, 178, 179, 181, 182, 183, 186, 188, 190, 194, 195, 201]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 14 rule :=
  Lift.compatible (k:=202) (rs:=[14, 30, 46, 62, 78, 93, 94, 95, 101, 102, 104, 105, 107, 110, 113, 114, 117, 118, 120, 127, 129, 131, 132, 133, 135, 136, 137, 140, 143, 147, 148, 152, 154, 155, 157, 158, 159, 162, 163, 168, 171, 172, 173, 177, 178, 179, 181, 182, 183, 186, 188, 190, 194, 195, 201]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 203 schedule 2877 (start 17) gridRef16x058 := runRef16x058

theorem grid : Lift.gate 203 15 17 frame split 36924
    (Carrier.stop 203 schedule gridRef16x058) = true := by decide +kernel

theorem entered : Lift.Entry rule 36924 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-13,-13,37,25⟩ 202 17 36924
    (Carrier.stop 203 schedule gridRef16x058) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 36924 ≤ 202 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 36924 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 201 [14, 30, 46, 62, 78, 93, 94, 95, 101, 102, 104, 105, 107, 110, 113, 114, 117, 118, 120, 127, 129, 131, 132, 133, 135, 136, 137, 140, 143, 147, 148, 152, 154, 155, 157, 158, 159, 162, 163, 168, 171, 172, 173, 177, 178, 179, 181, 182, 183, 186, 188, 190, 194, 195, 201]

theorem transferred : RawEntry witness split 36924 frame ∧ Lift.Compatible 14 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 36924 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 36924 (Lift.period 14) = turns split :=
  Lift.order (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=36924) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (36924+i)) 1212 (2,-2) :=
  Lift.carried (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=36924) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 202 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 36924 frame ∧
      Highway (fun i => orbit v (36924+i)) (Lift.period 14) (twice frame.unit) :=
  Completion.every (B:=202) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref16x058
