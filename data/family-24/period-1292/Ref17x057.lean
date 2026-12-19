import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef17x057 184 0x1000000000000000100200000000100200000100000000000000000100000000100200300000000100200000000100200000100000000000000000100000000000100000100200000000100200300400000000100000100200000000100000000100200000100200300000000000100000000100000000100000000000000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f 19 "" 16384 3320
#last_grid gridRef17x057 runRef17x057

namespace Ref17x057
def rule := Lift.literal 183 [15, 32, 49, 66, 83, 99, 100, 101, 102, 103, 105, 106, 108, 109, 111, 112, 113, 117, 120, 121, 123, 124, 127, 129, 130, 135, 136, 139, 141, 142, 143, 145, 146, 147, 148, 149, 151, 154, 155, 158, 159, 163, 164, 166, 167, 168, 169, 170, 172, 175, 176, 179, 180, 181, 182]
def split : Second.Split 15 := ⟨0,3,9,12,10,6,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-1,-18),.south⟩
def schedule := 0x1000000000000000100200000000100200000100000000000000000100000000100200300000000100200000000100200000100000000000000000100000000000100000100200000000100200300400000000100000100200000000100000000100200000100200300000000000100000000100000000100000000000000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f

theorem valid : Carrier.Law rule 184 schedule :=
  Lift.checked (k:=183) (rs:=[15, 32, 49, 66, 83, 99, 100, 101, 102, 103, 105, 106, 108, 109, 111, 112, 113, 117, 120, 121, 123, 124, 127, 129, 130, 135, 136, 139, 141, 142, 143, 145, 146, 147, 148, 149, 151, 154, 155, 158, 159, 163, 164, 166, 167, 168, 169, 170, 172, 175, 176, 179, 180, 181, 182]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 15 rule :=
  Lift.compatible (k:=183) (rs:=[15, 32, 49, 66, 83, 99, 100, 101, 102, 103, 105, 106, 108, 109, 111, 112, 113, 117, 120, 121, 123, 124, 127, 129, 130, 135, 136, 139, 141, 142, 143, 145, 146, 147, 148, 149, 151, 154, 155, 158, 159, 163, 164, 166, 167, 168, 169, 170, 172, 175, 176, 179, 180, 181, 182]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 184 schedule 3320 (start 19) gridRef17x057 := runRef17x057

theorem grid : Lift.gate 184 13 19 frame split 46829
    (Carrier.stop 184 schedule gridRef17x057) = true := by decide +kernel

theorem entered : Lift.Entry rule 46829 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-15,-19,33,41⟩ 183 19 46829
    (Carrier.stop 184 schedule gridRef17x057) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 46829 ≤ 183 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 46829 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 182 [15, 32, 49, 66, 83, 99, 100, 101, 102, 103, 105, 106, 108, 109, 111, 112, 113, 117, 120, 121, 123, 124, 127, 129, 130, 135, 136, 139, 141, 142, 143, 145, 146, 147, 148, 149, 151, 154, 155, 158, 159, 163, 164, 166, 167, 168, 169, 170, 172, 175, 176, 179, 180, 181, 182]

theorem transferred : RawEntry witness split 46829 frame ∧ Lift.Compatible 15 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 46829 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 46829 (Lift.period 15) = turns split :=
  Lift.order (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=46829) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (46829+i)) 1292 (-2,-2) :=
  Lift.carried (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=46829) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 183 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 46829 frame ∧
      Highway (fun i => orbit v (46829+i)) (Lift.period 15) (twice frame.unit) :=
  Completion.every (B:=183) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref17x057
