import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x517 155 0xc00d00000000000000000000000000000000000100200000000100200000100200000100000100000000100200000100200300400500600000100200300400500600700800900a00b00c00000100000000100000000100000100000100000100200000100200000000100200300400500600000100000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 15 "" 16384 3603
#last_grid gridRef13x517 runRef13x517

namespace Ref13x517
def rule := Lift.literal 154 [11, 24, 37, 50, 63, 75, 76, 78, 85, 86, 89, 92, 94, 96, 98, 99, 101, 102, 104, 117, 124, 127, 128, 130, 132, 135, 138, 139, 142, 143, 144, 145, 146, 147, 148, 149, 150, 151, 152]
def split : Second.Split 11 := ⟨4,6,10,4,3,1,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-2,-19),.south⟩
def schedule := 0xc00d00000000000000000000000000000000000100200000000100200000100200000100000100000000100200000100200300400500600000100200300400500600700800900a00b00c00000100000000100000000100000100000100000100200000100200000000100200300400500600000100000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 155 schedule :=
  Lift.checked (k:=154) (rs:=[11, 24, 37, 50, 63, 75, 76, 78, 85, 86, 89, 92, 94, 96, 98, 99, 101, 102, 104, 117, 124, 127, 128, 130, 132, 135, 138, 139, 142, 143, 144, 145, 146, 147, 148, 149, 150, 151, 152]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=154) (rs:=[11, 24, 37, 50, 63, 75, 76, 78, 85, 86, 89, 92, 94, 96, 98, 99, 101, 102, 104, 117, 124, 127, 128, 130, 132, 135, 138, 139, 142, 143, 144, 145, 146, 147, 148, 149, 150, 151, 152]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 155 schedule 3603 (start 15) gridRef13x517 := runRef13x517

theorem grid : Lift.gate 155 13 15 frame split 33211
    (Carrier.stop 155 schedule gridRef13x517) = true := by decide +kernel

theorem entered : Lift.Entry rule 33211 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-11,-20,32,30⟩ 154 15 33211
    (Carrier.stop 155 schedule gridRef13x517) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 33211 ≤ 154 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 33211 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 152 [11, 24, 37, 50, 63, 75, 76, 78, 85, 86, 89, 92, 94, 96, 98, 99, 101, 102, 104, 117, 124, 127, 128, 130, 132, 135, 138, 139, 142, 143, 144, 145, 146, 147, 148, 149, 150, 151, 152]

theorem transferred : RawEntry witness split 33211 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 33211 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 33211 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=33211) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (33211+i)) 972 (-2,-2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=33211) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 154 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 33211 frame ∧
      Highway (fun i => orbit v (33211+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=154) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x517
