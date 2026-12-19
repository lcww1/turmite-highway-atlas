import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x673 168 0xe00000000100000000100200000000000100200300400500600000000000100000000000000000100000100000000100200000100200000100200300000000100200300000100000100200000000000000000100000000000000100000000100000100000100000100000100200300400500600000100000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 11 "" 16384 1808
#last_grid gridRef15x673 runRef15x673

namespace Ref15x673
def rule := Lift.literal 167 [13, 28, 43, 58, 73, 87, 88, 90, 97, 99, 101, 103, 105, 106, 108, 109, 110, 111, 113, 114, 115, 116, 117, 120, 122, 126, 127, 131, 134, 137, 138, 140, 142, 143, 144, 145, 146, 148, 149, 150, 157, 158, 159, 162, 163, 165, 166]
def split : Second.Split 13 := ⟨4,0,1,6,11,12,rfl,rfl,rfl⟩
def frame : Frame := ⟨(19,-7),.east⟩
def schedule := 0xe00000000100000000100200000000000100200300400500600000000000100000000000000000100000100000000100200000100200000100200300000000100200300000100000100200000000000000000100000000000000100000000100000100000100000100000100200300400500600000100000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 168 schedule :=
  Lift.checked (k:=167) (rs:=[13, 28, 43, 58, 73, 87, 88, 90, 97, 99, 101, 103, 105, 106, 108, 109, 110, 111, 113, 114, 115, 116, 117, 120, 122, 126, 127, 131, 134, 137, 138, 140, 142, 143, 144, 145, 146, 148, 149, 150, 157, 158, 159, 162, 163, 165, 166]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=167) (rs:=[13, 28, 43, 58, 73, 87, 88, 90, 97, 99, 101, 103, 105, 106, 108, 109, 110, 111, 113, 114, 115, 116, 117, 120, 122, 126, 127, 131, 134, 137, 138, 140, 142, 143, 144, 145, 146, 148, 149, 150, 157, 158, 159, 162, 163, 165, 166]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 168 schedule 1808 (start 11) gridRef15x673 := runRef15x673

theorem grid : Lift.gate 168 18 11 frame split 25786
    (Carrier.stop 168 schedule gridRef15x673) = true := by decide +kernel

theorem entered : Lift.Entry rule 25786 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-7,-13,34,31⟩ 167 11 25786
    (Carrier.stop 168 schedule gridRef15x673) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 25786 ≤ 167 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 25786 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 166 [13, 28, 43, 58, 73, 87, 88, 90, 97, 99, 101, 103, 105, 106, 108, 109, 110, 111, 113, 114, 115, 116, 117, 120, 122, 126, 127, 131, 134, 137, 138, 140, 142, 143, 144, 145, 146, 148, 149, 150, 157, 158, 159, 162, 163, 165, 166]

theorem transferred : RawEntry witness split 25786 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 25786 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 25786 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=25786) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (25786+i)) 1132 (2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=25786) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 167 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 25786 frame ∧
      Highway (fun i => orbit v (25786+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=167) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x673
