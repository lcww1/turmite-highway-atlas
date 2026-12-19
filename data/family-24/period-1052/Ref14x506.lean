import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef14x506 152 0xd00000100000000100000100000100200300000100000100000000100000100200300000000100000000000000000100000100200300000000100000000100000100200000100000100200000100000100000100200300400500600000000100200300000000000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 11 "" 16384 2103
#last_grid gridRef14x506 runRef14x506

namespace Ref14x506
def rule := Lift.literal 151 [12, 26, 40, 54, 68, 81, 82, 83, 84, 85, 89, 90, 97, 99, 101, 104, 106, 109, 111, 112, 114, 115, 119, 121, 122, 123, 124, 125, 127, 128, 132, 134, 135, 137, 139, 143, 145, 147, 148, 150]
def split : Second.Split 12 := ⟨3,5,12,6,5,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-2,-19),.south⟩
def schedule := 0xd00000100000000100000100000100200300000100000100000000100000100200300000000100000000000000000100000100200300000000100000000100000100200000100000100200000100000100000100200300400500600000000100200300000000000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 152 schedule :=
  Lift.checked (k:=151) (rs:=[12, 26, 40, 54, 68, 81, 82, 83, 84, 85, 89, 90, 97, 99, 101, 104, 106, 109, 111, 112, 114, 115, 119, 121, 122, 123, 124, 125, 127, 128, 132, 134, 135, 137, 139, 143, 145, 147, 148, 150]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=151) (rs:=[12, 26, 40, 54, 68, 81, 82, 83, 84, 85, 89, 90, 97, 99, 101, 104, 106, 109, 111, 112, 114, 115, 119, 121, 122, 123, 124, 125, 127, 128, 132, 134, 135, 137, 139, 143, 145, 147, 148, 150]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 152 schedule 2103 (start 11) gridRef14x506 := runRef14x506

theorem grid : Lift.gate 152 13 11 frame split 21815
    (Carrier.stop 152 schedule gridRef14x506) = true := by decide +kernel

theorem entered : Lift.Entry rule 21815 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-7,-20,25,26⟩ 151 11 21815
    (Carrier.stop 152 schedule gridRef14x506) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 21815 ≤ 151 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 21815 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 150 [12, 26, 40, 54, 68, 81, 82, 83, 84, 85, 89, 90, 97, 99, 101, 104, 106, 109, 111, 112, 114, 115, 119, 121, 122, 123, 124, 125, 127, 128, 132, 134, 135, 137, 139, 143, 145, 147, 148, 150]

theorem transferred : RawEntry witness split 21815 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 21815 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 21815 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=21815) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (21815+i)) 1052 (-2,-2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=21815) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 151 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 21815 frame ∧
      Highway (fun i => orbit v (21815+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=151) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref14x506
