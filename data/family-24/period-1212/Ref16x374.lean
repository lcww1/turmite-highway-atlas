import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef16x374 145 0xf01001100000000100200000100200300400000100000100200000100000000000000000000000100200000000100200300000000100200300400500000100000000100200300400500600700000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e 15 "" 16384 2340
#last_grid gridRef16x374 runRef16x374

namespace Ref16x374
def rule := Lift.literal 144 [14, 30, 46, 62, 78, 93, 101, 102, 104, 110, 111, 115, 116, 119, 120, 121, 122, 123, 124, 125, 127, 130, 132, 137, 140, 141]
def split : Second.Split 14 := ⟨10,1,0,1,11,14,rfl,rfl,rfl⟩
def frame : Frame := ⟨(1,-16),.south⟩
def schedule := 0xf01001100000000100200000100200300400000100000100200000100000000000000000000000100200000000100200300000000100200300400500000100000000100200300400500600700000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e

theorem valid : Carrier.Law rule 145 schedule :=
  Lift.checked (k:=144) (rs:=[14, 30, 46, 62, 78, 93, 101, 102, 104, 110, 111, 115, 116, 119, 120, 121, 122, 123, 124, 125, 127, 130, 132, 137, 140, 141]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 14 rule :=
  Lift.compatible (k:=144) (rs:=[14, 30, 46, 62, 78, 93, 101, 102, 104, 110, 111, 115, 116, 119, 120, 121, 122, 123, 124, 125, 127, 130, 132, 137, 140, 141]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 145 schedule 2340 (start 15) gridRef16x374 := runRef16x374

theorem grid : Lift.gate 145 14 15 frame split 35029
    (Carrier.stop 145 schedule gridRef16x374) = true := by decide +kernel

theorem entered : Lift.Entry rule 35029 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-11,-18,30,37⟩ 144 15 35029
    (Carrier.stop 145 schedule gridRef16x374) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 35029 ≤ 144 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 35029 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 141 [14, 30, 46, 62, 78, 93, 101, 102, 104, 110, 111, 115, 116, 119, 120, 121, 122, 123, 124, 125, 127, 130, 132, 137, 140, 141]

theorem transferred : RawEntry witness split 35029 frame ∧ Lift.Compatible 14 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 35029 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 35029 (Lift.period 14) = turns split :=
  Lift.order (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=35029) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (35029+i)) 1212 (-2,-2) :=
  Lift.carried (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=35029) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 144 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 35029 frame ∧
      Highway (fun i => orbit v (35029+i)) (Lift.period 14) (twice frame.unit) :=
  Completion.every (B:=144) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref16x374
