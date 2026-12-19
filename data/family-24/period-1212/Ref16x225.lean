import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef16x225 160 0xf00000100000000000100200000000100000000100200000000100200000100000100000100200300400500000100000000100000000000100200000100200300400000100200000000000100000000000000100000000100200300000000100200000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e 17 "" 16384 2521
#last_grid gridRef16x225 runRef16x225

namespace Ref16x225
def rule := Lift.literal 159 [14, 30, 46, 62, 78, 93, 94, 97, 98, 102, 103, 105, 106, 107, 108, 110, 111, 112, 115, 120, 123, 124, 125, 127, 128, 130, 136, 138, 140, 143, 144, 147, 148, 150, 151, 154, 155, 156, 158]
def split : Second.Split 14 := ⟨1,2,0,10,10,14,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-6,-11),.south⟩
def schedule := 0xf00000100000000000100200000000100000000100200000000100200000100000100000100200300400500000100000000100000000000100200000100200300400000100200000000000100000000000000100000000100200300000000100200000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e

theorem valid : Carrier.Law rule 160 schedule :=
  Lift.checked (k:=159) (rs:=[14, 30, 46, 62, 78, 93, 94, 97, 98, 102, 103, 105, 106, 107, 108, 110, 111, 112, 115, 120, 123, 124, 125, 127, 128, 130, 136, 138, 140, 143, 144, 147, 148, 150, 151, 154, 155, 156, 158]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 14 rule :=
  Lift.compatible (k:=159) (rs:=[14, 30, 46, 62, 78, 93, 94, 97, 98, 102, 103, 105, 106, 107, 108, 110, 111, 112, 115, 120, 123, 124, 125, 127, 128, 130, 136, 138, 140, 143, 144, 147, 148, 150, 151, 154, 155, 156, 158]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 160 schedule 2521 (start 17) gridRef16x225 := runRef16x225

theorem grid : Lift.gate 160 13 17 frame split 26679
    (Carrier.stop 160 schedule gridRef16x225) = true := by decide +kernel

theorem entered : Lift.Entry rule 26679 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-13,-12,29,25⟩ 159 17 26679
    (Carrier.stop 160 schedule gridRef16x225) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 26679 ≤ 159 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 26679 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 158 [14, 30, 46, 62, 78, 93, 94, 97, 98, 102, 103, 105, 106, 107, 108, 110, 111, 112, 115, 120, 123, 124, 125, 127, 128, 130, 136, 138, 140, 143, 144, 147, 148, 150, 151, 154, 155, 156, 158]

theorem transferred : RawEntry witness split 26679 frame ∧ Lift.Compatible 14 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 26679 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 26679 (Lift.period 14) = turns split :=
  Lift.order (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=26679) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (26679+i)) 1212 (-2,-2) :=
  Lift.carried (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=26679) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 159 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 26679 frame ∧
      Highway (fun i => orbit v (26679+i)) (Lift.period 14) (twice frame.unit) :=
  Completion.every (B:=159) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref16x225
