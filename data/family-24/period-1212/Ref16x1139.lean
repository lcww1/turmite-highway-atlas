import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef16x1139 176 0xf00000000000000000100000100200300000000100200300000100200300400000000100200300400000100200000000000100200000000000100200300000100000000100200300400500600000100200000100200000100000100000000000000100200300400500600700800000000100200300000000000000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e 17 "" 16384 2273
#last_grid gridRef16x1139 runRef16x1139

namespace Ref16x1139
def rule := Lift.literal 175 [14, 30, 46, 62, 78, 93, 94, 95, 96, 97, 101, 102, 111, 112, 113, 114, 116, 118, 121, 124, 131, 132, 134, 138, 139, 140, 143, 144, 145, 148, 153, 154, 159, 163, 164, 168, 170, 171, 172, 173, 174]
def split : Second.Split 14 := ⟨5,10,14,6,2,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-4,-21),.south⟩
def schedule := 0xf00000000000000000100000100200300000000100200300000100200300400000000100200300400000100200000000000100200000000000100200300000100000000100200300400500600000100200000100200000100000100000000000000100200300400500600700800000000100200300000000000000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e

theorem valid : Carrier.Law rule 176 schedule :=
  Lift.checked (k:=175) (rs:=[14, 30, 46, 62, 78, 93, 94, 95, 96, 97, 101, 102, 111, 112, 113, 114, 116, 118, 121, 124, 131, 132, 134, 138, 139, 140, 143, 144, 145, 148, 153, 154, 159, 163, 164, 168, 170, 171, 172, 173, 174]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 14 rule :=
  Lift.compatible (k:=175) (rs:=[14, 30, 46, 62, 78, 93, 94, 95, 96, 97, 101, 102, 111, 112, 113, 114, 116, 118, 121, 124, 131, 132, 134, 138, 139, 140, 143, 144, 145, 148, 153, 154, 159, 163, 164, 168, 170, 171, 172, 173, 174]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 176 schedule 2273 (start 17) gridRef16x1139 := runRef16x1139

theorem grid : Lift.gate 176 13 17 frame split 28011
    (Carrier.stop 176 schedule gridRef16x1139) = true := by decide +kernel

theorem entered : Lift.Entry rule 28011 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-13,-22,29,31⟩ 175 17 28011
    (Carrier.stop 176 schedule gridRef16x1139) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 28011 ≤ 175 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 28011 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 174 [14, 30, 46, 62, 78, 93, 94, 95, 96, 97, 101, 102, 111, 112, 113, 114, 116, 118, 121, 124, 131, 132, 134, 138, 139, 140, 143, 144, 145, 148, 153, 154, 159, 163, 164, 168, 170, 171, 172, 173, 174]

theorem transferred : RawEntry witness split 28011 frame ∧ Lift.Compatible 14 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 28011 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 28011 (Lift.period 14) = turns split :=
  Lift.order (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=28011) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (28011+i)) 1212 (-2,-2) :=
  Lift.carried (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=28011) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 175 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 28011 frame ∧
      Highway (fun i => orbit v (28011+i)) (Lift.period 14) (twice frame.unit) :=
  Completion.every (B:=175) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref16x1139
