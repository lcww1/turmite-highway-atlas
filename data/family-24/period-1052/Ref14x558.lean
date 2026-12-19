import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef14x558 134 0xd00e00f01001100000000100200000000000000100000100200300000000100000000100000100200000100000100200000100000100000100200300400500600000000100200300000000000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 11 "" 16384 1369
#last_grid gridRef14x558 runRef14x558

namespace Ref14x558
def rule := Lift.literal 133 [12, 26, 40, 54, 68, 81, 82, 83, 84, 85, 89, 90, 97, 99, 101, 104, 106, 109, 111, 112, 114, 115, 119, 121, 122, 123, 124, 127, 128]
def split : Second.Split 12 := ⟨3,9,12,6,1,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(0,-17),.south⟩
def schedule := 0xd00e00f01001100000000100200000000000000100000100200300000000100000000100000100200000100000100200000100000100000100200300400500600000000100200300000000000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 134 schedule :=
  Lift.checked (k:=133) (rs:=[12, 26, 40, 54, 68, 81, 82, 83, 84, 85, 89, 90, 97, 99, 101, 104, 106, 109, 111, 112, 114, 115, 119, 121, 122, 123, 124, 127, 128]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=133) (rs:=[12, 26, 40, 54, 68, 81, 82, 83, 84, 85, 89, 90, 97, 99, 101, 104, 106, 109, 111, 112, 114, 115, 119, 121, 122, 123, 124, 127, 128]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 134 schedule 1369 (start 11) gridRef14x558 := runRef14x558

theorem grid : Lift.gate 134 13 11 frame split 15619
    (Carrier.stop 134 schedule gridRef14x558) = true := by decide +kernel

theorem entered : Lift.Entry rule 15619 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-7,-18,21,24⟩ 133 11 15619
    (Carrier.stop 134 schedule gridRef14x558) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 15619 ≤ 133 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 15619 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 128 [12, 26, 40, 54, 68, 81, 82, 83, 84, 85, 89, 90, 97, 99, 101, 104, 106, 109, 111, 112, 114, 115, 119, 121, 122, 123, 124, 127, 128]

theorem transferred : RawEntry witness split 15619 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 15619 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 15619 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=15619) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (15619+i)) 1052 (-2,-2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=15619) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 133 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 15619 frame ∧
      Highway (fun i => orbit v (15619+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=133) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref14x558
