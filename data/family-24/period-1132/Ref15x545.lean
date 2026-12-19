import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x545 152 0xe00000000100000100000100200000100200300000000000000000000100000100000100200300000000100000100000000100000100000100200300400500600000100000100200300400500000100000100200300400000100200300000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 14 "" 16384 2407
#last_grid gridRef15x545 runRef15x545

namespace Ref15x545
def rule := Lift.literal 151 [13, 28, 43, 58, 73, 87, 88, 89, 93, 98, 100, 106, 108, 115, 117, 119, 120, 122, 124, 125, 129, 131, 133, 134, 135, 136, 137, 138, 142, 145, 147, 149, 150]
def split : Second.Split 13 := ⟨3,2,13,7,9,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(0,-17),.south⟩
def schedule := 0xe00000000100000100000100200000100200300000000000000000000100000100000100200300000000100000100000000100000100000100200300400500600000100000100200300400500000100000100200300400000100200300000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 152 schedule :=
  Lift.checked (k:=151) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 93, 98, 100, 106, 108, 115, 117, 119, 120, 122, 124, 125, 129, 131, 133, 134, 135, 136, 137, 138, 142, 145, 147, 149, 150]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=151) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 93, 98, 100, 106, 108, 115, 117, 119, 120, 122, 124, 125, 129, 131, 133, 134, 135, 136, 137, 138, 142, 145, 147, 149, 150]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 152 schedule 2407 (start 14) gridRef15x545 := runRef15x545

theorem grid : Lift.gate 152 13 14 frame split 31323
    (Carrier.stop 152 schedule gridRef15x545) = true := by decide +kernel

theorem entered : Lift.Entry rule 31323 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-10,-18,28,30⟩ 151 14 31323
    (Carrier.stop 152 schedule gridRef15x545) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 31323 ≤ 151 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 31323 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 150 [13, 28, 43, 58, 73, 87, 88, 89, 93, 98, 100, 106, 108, 115, 117, 119, 120, 122, 124, 125, 129, 131, 133, 134, 135, 136, 137, 138, 142, 145, 147, 149, 150]

theorem transferred : RawEntry witness split 31323 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 31323 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 31323 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=31323) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (31323+i)) 1132 (-2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=31323) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 151 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 31323 frame ∧
      Highway (fun i => orbit v (31323+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=151) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x545
