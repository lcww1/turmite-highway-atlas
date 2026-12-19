import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef16x433 242 0xf00000100200300000000000000100000100200300000100000000100200000000100200000100000100200000000100000100000000000100200000000100200300000000100200300400500000100200300000100000000100200300400000000000100200000100200000000000100000000100000000100200000000000100000000100000100200300000000100200300000100200000100200000000000100000000000100000100000100200300400500600000100000000100200000000100200000100200000100000000100000000100200300400500000000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e 13 "" 16384 4122
#last_grid gridRef16x433 runRef16x433

namespace Ref16x433
def rule := Lift.literal 241 [14, 30, 46, 62, 78, 93, 94, 95, 101, 102, 104, 105, 107, 110, 113, 114, 117, 118, 120, 127, 129, 131, 132, 133, 135, 136, 137, 140, 143, 147, 148, 152, 154, 155, 157, 158, 159, 162, 163, 165, 166, 168, 169, 170, 173, 176, 177, 178, 183, 184, 186, 190, 196, 197, 201, 202, 205, 206, 207, 209, 211, 212, 215, 217, 220, 221, 224, 225, 227, 231, 233, 234, 235, 236, 240]
def split : Second.Split 14 := ⟨9,10,1,2,2,13,rfl,rfl,rfl⟩
def frame : Frame := ⟨(21,-9),.east⟩
def schedule := 0xf00000100200300000000000000100000100200300000100000000100200000000100200000100000100200000000100000100000000000100200000000100200300000000100200300400500000100200300000100000000100200300400000000000100200000100200000000000100000000100000000100200000000000100000000100000100200300000000100200300000100200000100200000000000100000000000100000100000100200300400500600000100000000100200000000100200000100200000100000000100000000100200300400500000000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e

theorem valid : Carrier.Law rule 242 schedule :=
  Lift.checked (k:=241) (rs:=[14, 30, 46, 62, 78, 93, 94, 95, 101, 102, 104, 105, 107, 110, 113, 114, 117, 118, 120, 127, 129, 131, 132, 133, 135, 136, 137, 140, 143, 147, 148, 152, 154, 155, 157, 158, 159, 162, 163, 165, 166, 168, 169, 170, 173, 176, 177, 178, 183, 184, 186, 190, 196, 197, 201, 202, 205, 206, 207, 209, 211, 212, 215, 217, 220, 221, 224, 225, 227, 231, 233, 234, 235, 236, 240]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 14 rule :=
  Lift.compatible (k:=241) (rs:=[14, 30, 46, 62, 78, 93, 94, 95, 101, 102, 104, 105, 107, 110, 113, 114, 117, 118, 120, 127, 129, 131, 132, 133, 135, 136, 137, 140, 143, 147, 148, 152, 154, 155, 157, 158, 159, 162, 163, 165, 166, 168, 169, 170, 173, 176, 177, 178, 183, 184, 186, 190, 196, 197, 201, 202, 205, 206, 207, 209, 211, 212, 215, 217, 220, 221, 224, 225, 227, 231, 233, 234, 235, 236, 240]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 242 schedule 4122 (start 13) gridRef16x433 := runRef16x433

theorem grid : Lift.gate 242 20 13 frame split 41770
    (Carrier.stop 242 schedule gridRef16x433) = true := by decide +kernel

theorem entered : Lift.Entry rule 41770 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-9,-17,35,33⟩ 241 13 41770
    (Carrier.stop 242 schedule gridRef16x433) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 41770 ≤ 241 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 41770 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 240 [14, 30, 46, 62, 78, 93, 94, 95, 101, 102, 104, 105, 107, 110, 113, 114, 117, 118, 120, 127, 129, 131, 132, 133, 135, 136, 137, 140, 143, 147, 148, 152, 154, 155, 157, 158, 159, 162, 163, 165, 166, 168, 169, 170, 173, 176, 177, 178, 183, 184, 186, 190, 196, 197, 201, 202, 205, 206, 207, 209, 211, 212, 215, 217, 220, 221, 224, 225, 227, 231, 233, 234, 235, 236, 240]

theorem transferred : RawEntry witness split 41770 frame ∧ Lift.Compatible 14 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 41770 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 41770 (Lift.period 14) = turns split :=
  Lift.order (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=41770) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (41770+i)) 1212 (2,-2) :=
  Lift.carried (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=41770) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 241 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 41770 frame ∧
      Highway (fun i => orbit v (41770+i)) (Lift.period 14) (twice frame.unit) :=
  Completion.every (B:=241) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref16x433
