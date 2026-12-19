import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x481 163 0xc00d00e00f01001100000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100000100200000000000100200000000100200000100000100000000000000000000100200000100000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 11 "" 16384 1536
#last_grid gridRef13x481 runRef13x481

namespace Ref13x481
def rule := Lift.literal 162 [11, 24, 37, 50, 63, 75, 76, 78, 81, 82, 83, 84, 85, 86, 88, 90, 93, 94, 97, 98, 99, 102, 104, 117, 130, 143, 156]
def split : Second.Split 11 := ⟨4,0,1,4,9,10,rfl,rfl,rfl⟩
def frame : Frame := ⟨(19,-7),.east⟩
def schedule := 0xc00d00e00f01001100000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100000100200000000000100200000000100200000100000100000000000000000000100200000100000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 163 schedule :=
  Lift.checked (k:=162) (rs:=[11, 24, 37, 50, 63, 75, 76, 78, 81, 82, 83, 84, 85, 86, 88, 90, 93, 94, 97, 98, 99, 102, 104, 117, 130, 143, 156]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=162) (rs:=[11, 24, 37, 50, 63, 75, 76, 78, 81, 82, 83, 84, 85, 86, 88, 90, 93, 94, 97, 98, 99, 102, 104, 117, 130, 143, 156]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 163 schedule 1536 (start 11) gridRef13x481 := runRef13x481

theorem grid : Lift.gate 163 20 11 frame split 18790
    (Carrier.stop 163 schedule gridRef13x481) = true := by decide +kernel

theorem entered : Lift.Entry rule 18790 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-7,-15,28,27⟩ 162 11 18790
    (Carrier.stop 163 schedule gridRef13x481) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 18790 ≤ 162 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 18790 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 105 [11, 24, 37, 50, 63, 75, 76, 78, 81, 82, 83, 84, 85, 86, 88, 90, 93, 94, 97, 98, 99, 102, 104]

theorem transferred : RawEntry witness split 18790 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 18790 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 18790 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=18790) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (18790+i)) 972 (2,-2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=18790) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 162 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 18790 frame ∧
      Highway (fun i => orbit v (18790+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=162) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x481
