import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef16x617 170 0xf00000100000100000000000100200300000000100000100200000000100000000000100200000100200300400000000000100200000100000100000000000100000100200000100200300400500000000000000000000100000000100200000000100000100000100200000000100200000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e 14 "" 16384 5763
#last_grid gridRef16x617 runRef16x617

namespace Ref16x617
def rule := Lift.literal 169 [14, 30, 46, 62, 78, 93, 94, 97, 98, 101, 103, 105, 106, 109, 110, 112, 113, 114, 115, 116, 117, 123, 126, 128, 129, 130, 132, 134, 137, 138, 139, 144, 147, 148, 149, 151, 152, 155, 157, 158, 162, 163, 164, 166, 168]
def split : Second.Split 14 := ⟨3,2,2,8,10,12,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-6,-11),.south⟩
def schedule := 0xf00000100000100000000000100200300000000100000100200000000100000000000100200000100200300400000000000100200000100000100000000000100000100200000100200300400500000000000000000000100000000100200000000100000100000100200000000100200000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e

theorem valid : Carrier.Law rule 170 schedule :=
  Lift.checked (k:=169) (rs:=[14, 30, 46, 62, 78, 93, 94, 97, 98, 101, 103, 105, 106, 109, 110, 112, 113, 114, 115, 116, 117, 123, 126, 128, 129, 130, 132, 134, 137, 138, 139, 144, 147, 148, 149, 151, 152, 155, 157, 158, 162, 163, 164, 166, 168]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 14 rule :=
  Lift.compatible (k:=169) (rs:=[14, 30, 46, 62, 78, 93, 94, 97, 98, 101, 103, 105, 106, 109, 110, 112, 113, 114, 115, 116, 117, 123, 126, 128, 129, 130, 132, 134, 137, 138, 139, 144, 147, 148, 149, 151, 152, 155, 157, 158, 162, 163, 164, 166, 168]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 170 schedule 5763 (start 14) gridRef16x617 := runRef16x617

theorem grid : Lift.gate 170 14 14 frame split 56443
    (Carrier.stop 170 schedule gridRef16x617) = true := by decide +kernel

theorem entered : Lift.Entry rule 56443 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-10,-13,32,40⟩ 169 14 56443
    (Carrier.stop 170 schedule gridRef16x617) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 56443 ≤ 169 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 56443 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 168 [14, 30, 46, 62, 78, 93, 94, 97, 98, 101, 103, 105, 106, 109, 110, 112, 113, 114, 115, 116, 117, 123, 126, 128, 129, 130, 132, 134, 137, 138, 139, 144, 147, 148, 149, 151, 152, 155, 157, 158, 162, 163, 164, 166, 168]

theorem transferred : RawEntry witness split 56443 frame ∧ Lift.Compatible 14 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 56443 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 56443 (Lift.period 14) = turns split :=
  Lift.order (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=56443) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (56443+i)) 1212 (-2,-2) :=
  Lift.carried (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=56443) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 169 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 56443 frame ∧
      Highway (fun i => orbit v (56443+i)) (Lift.period 14) (twice frame.unit) :=
  Completion.every (B:=169) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref16x617
