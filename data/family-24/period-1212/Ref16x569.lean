import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef16x569 146 0xf01000000100000000000100000000100200000000000100200300400500600000100200000100200000100000100000000000000100200300400500600700800000000100200300000000000000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e 11 "" 16384 1215
#last_grid gridRef16x569 runRef16x569

namespace Ref16x569
def rule := Lift.literal 145 [14, 30, 46, 62, 78, 93, 94, 95, 96, 97, 101, 102, 111, 112, 113, 114, 116, 118, 121, 124, 131, 132, 133, 136, 137, 139, 140, 141, 143]
def split : Second.Split 14 := ⟨2,11,14,9,1,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(0,-17),.south⟩
def schedule := 0xf01000000100000000000100000000100200000000000100200300400500600000100200000100200000100000100000000000000100200300400500600700800000000100200300000000000000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e

theorem valid : Carrier.Law rule 146 schedule :=
  Lift.checked (k:=145) (rs:=[14, 30, 46, 62, 78, 93, 94, 95, 96, 97, 101, 102, 111, 112, 113, 114, 116, 118, 121, 124, 131, 132, 133, 136, 137, 139, 140, 141, 143]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 14 rule :=
  Lift.compatible (k:=145) (rs:=[14, 30, 46, 62, 78, 93, 94, 95, 96, 97, 101, 102, 111, 112, 113, 114, 116, 118, 121, 124, 131, 132, 133, 136, 137, 139, 140, 141, 143]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 146 schedule 1215 (start 11) gridRef16x569 := runRef16x569

theorem grid : Lift.gate 146 13 11 frame split 17051
    (Carrier.stop 146 schedule gridRef16x569) = true := by decide +kernel

theorem entered : Lift.Entry rule 17051 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-7,-18,23,24⟩ 145 11 17051
    (Carrier.stop 146 schedule gridRef16x569) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 17051 ≤ 145 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 17051 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 143 [14, 30, 46, 62, 78, 93, 94, 95, 96, 97, 101, 102, 111, 112, 113, 114, 116, 118, 121, 124, 131, 132, 133, 136, 137, 139, 140, 141, 143]

theorem transferred : RawEntry witness split 17051 frame ∧ Lift.Compatible 14 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 17051 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 17051 (Lift.period 14) = turns split :=
  Lift.order (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=17051) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (17051+i)) 1212 (-2,-2) :=
  Lift.carried (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=17051) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 145 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 17051 frame ∧
      Highway (fun i => orbit v (17051+i)) (Lift.period 14) (twice frame.unit) :=
  Completion.every (B:=145) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref16x569
