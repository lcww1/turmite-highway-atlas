import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x337 181 0xe00000100200000000100200000000000000000100200000000100200000100000100200300400000000000100200300000100000100000100000100000000100000100000000100200300400000100000100200300000000000100000000000100200300000000100000000100200000000100200300000000000000100000000000000100200300000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 11 "" 16384 3156
#last_grid gridRef15x337 runRef15x337

namespace Ref15x337
def rule := Lift.literal 180 [13, 28, 43, 58, 73, 87, 88, 89, 93, 94, 95, 96, 98, 99, 100, 101, 105, 106, 109, 110, 112, 113, 117, 118, 119, 121, 122, 123, 127, 129, 134, 135, 137, 139, 140, 142, 144, 146, 148, 152, 153, 154, 159, 161, 164, 165, 168, 169, 170, 171, 172, 175, 176, 179]
def split : Second.Split 13 := ⟨8,11,12,2,0,1,rfl,rfl,rfl⟩
def frame : Frame := ⟨(21,-5),.east⟩
def schedule := 0xe00000100200000000100200000000000000000100200000000100200000100000100200300400000000000100200300000100000100000100000100000000100000100000000100200300400000100000100200300000000000100000000000100200300000000100000000100200000000100200300000000000000100000000000000100200300000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 181 schedule :=
  Lift.checked (k:=180) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 93, 94, 95, 96, 98, 99, 100, 101, 105, 106, 109, 110, 112, 113, 117, 118, 119, 121, 122, 123, 127, 129, 134, 135, 137, 139, 140, 142, 144, 146, 148, 152, 153, 154, 159, 161, 164, 165, 168, 169, 170, 171, 172, 175, 176, 179]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=180) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 93, 94, 95, 96, 98, 99, 100, 101, 105, 106, 109, 110, 112, 113, 117, 118, 119, 121, 122, 123, 127, 129, 134, 135, 137, 139, 140, 142, 144, 146, 148, 152, 153, 154, 159, 161, 164, 165, 168, 169, 170, 171, 172, 175, 176, 179]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 181 schedule 3156 (start 11) gridRef15x337 := runRef15x337

theorem grid : Lift.gate 181 20 11 frame split 30758
    (Carrier.stop 181 schedule gridRef15x337) = true := by decide +kernel

theorem entered : Lift.Entry rule 30758 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-7,-13,30,32⟩ 180 11 30758
    (Carrier.stop 181 schedule gridRef15x337) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 30758 ≤ 180 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 30758 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 179 [13, 28, 43, 58, 73, 87, 88, 89, 93, 94, 95, 96, 98, 99, 100, 101, 105, 106, 109, 110, 112, 113, 117, 118, 119, 121, 122, 123, 127, 129, 134, 135, 137, 139, 140, 142, 144, 146, 148, 152, 153, 154, 159, 161, 164, 165, 168, 169, 170, 171, 172, 175, 176, 179]

theorem transferred : RawEntry witness split 30758 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 30758 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 30758 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=30758) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (30758+i)) 1132 (2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=30758) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 180 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 30758 frame ∧
      Highway (fun i => orbit v (30758+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=180) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x337
