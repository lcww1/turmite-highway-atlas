import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef16x000 176 0xf01001100000100000000000100000100200000000100000100200000100000000000100000100000100200000100000100200300000100000100000000000100000100000000000000100200300400000000000100000000000000000000000100000000000100200000000100000000100000100000100200000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e 24 "" 16384 4519
#last_grid gridRef16x000 runRef16x000

namespace Ref16x000
def rule := Lift.literal 175 [14, 30, 46, 62, 78, 93, 94, 97, 99, 101, 102, 104, 105, 108, 109, 110, 112, 113, 114, 115, 116, 117, 118, 120, 121, 122, 127, 128, 129, 130, 132, 134, 135, 136, 138, 140, 144, 146, 149, 151, 153, 154, 155, 157, 160, 162, 163, 166, 168, 169, 170, 172]
def split : Second.Split 14 := ⟨0,0,0,11,12,14,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-16,-7),.south⟩
def schedule := 0xf01001100000100000000000100000100200000000100000100200000100000000000100000100000100200000100000100200300000100000100000000000100000100000000000000100200300400000000000100000000000000000000000100000000000100200000000100000000100000100000100200000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e

theorem valid : Carrier.Law rule 176 schedule :=
  Lift.checked (k:=175) (rs:=[14, 30, 46, 62, 78, 93, 94, 97, 99, 101, 102, 104, 105, 108, 109, 110, 112, 113, 114, 115, 116, 117, 118, 120, 121, 122, 127, 128, 129, 130, 132, 134, 135, 136, 138, 140, 144, 146, 149, 151, 153, 154, 155, 157, 160, 162, 163, 166, 168, 169, 170, 172]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 14 rule :=
  Lift.compatible (k:=175) (rs:=[14, 30, 46, 62, 78, 93, 94, 97, 99, 101, 102, 104, 105, 108, 109, 110, 112, 113, 114, 115, 116, 117, 118, 120, 121, 122, 127, 128, 129, 130, 132, 134, 135, 136, 138, 140, 144, 146, 149, 151, 153, 154, 155, 157, 160, 162, 163, 166, 168, 169, 170, 172]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 176 schedule 4519 (start 24) gridRef16x000 := runRef16x000

theorem grid : Lift.gate 176 19 24 frame split 43215
    (Carrier.stop 176 schedule gridRef16x000) = true := by decide +kernel

theorem entered : Lift.Entry rule 43215 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-20,-14,36,31⟩ 175 24 43215
    (Carrier.stop 176 schedule gridRef16x000) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 43215 ≤ 175 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 43215 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 172 [14, 30, 46, 62, 78, 93, 94, 97, 99, 101, 102, 104, 105, 108, 109, 110, 112, 113, 114, 115, 116, 117, 118, 120, 121, 122, 127, 128, 129, 130, 132, 134, 135, 136, 138, 140, 144, 146, 149, 151, 153, 154, 155, 157, 160, 162, 163, 166, 168, 169, 170, 172]

theorem transferred : RawEntry witness split 43215 frame ∧ Lift.Compatible 14 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 43215 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 43215 (Lift.period 14) = turns split :=
  Lift.order (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=43215) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (43215+i)) 1212 (-2,-2) :=
  Lift.carried (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=43215) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 175 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 43215 frame ∧
      Highway (fun i => orbit v (43215+i)) (Lift.period 14) (twice frame.unit) :=
  Completion.every (B:=175) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref16x000
