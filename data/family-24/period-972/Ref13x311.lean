import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x311 123 0xc00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01001101200000000000000100000000100000000100200300000000100200300400500000100000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 12 "" 16384 1439
#last_grid gridRef13x311 runRef13x311

namespace Ref13x311
def rule := Lift.literal 122 [11, 24, 37, 50, 63, 75, 76, 78, 84, 85, 89, 90, 92, 93, 95, 96, 97, 98, 117]
def split : Second.Split 11 := ⟨2,5,11,6,4,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(0,-17),.south⟩
def schedule := 0xc00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01001101200000000000000100000000100000000100200300000000100200300400500000100000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 123 schedule :=
  Lift.checked (k:=122) (rs:=[11, 24, 37, 50, 63, 75, 76, 78, 84, 85, 89, 90, 92, 93, 95, 96, 97, 98, 117]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=122) (rs:=[11, 24, 37, 50, 63, 75, 76, 78, 84, 85, 89, 90, 92, 93, 95, 96, 97, 98, 117]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 123 schedule 1439 (start 12) gridRef13x311 := runRef13x311

theorem grid : Lift.gate 123 13 12 frame split 17423
    (Carrier.stop 123 schedule gridRef13x311) = true := by decide +kernel

theorem entered : Lift.Entry rule 17423 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-8,-18,24,27⟩ 122 12 17423
    (Carrier.stop 123 schedule gridRef13x311) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 17423 ≤ 122 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 17423 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 105 [11, 24, 37, 50, 63, 75, 76, 78, 84, 85, 89, 90, 92, 93, 95, 96, 97, 98]

theorem transferred : RawEntry witness split 17423 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 17423 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 17423 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=17423) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (17423+i)) 972 (-2,-2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=17423) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 122 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 17423 frame ∧
      Highway (fun i => orbit v (17423+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=122) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x311
