import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x476 150 0xc00d00e00f01001100000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00000100200300000100200300400500600700800000100200000100200000000000000100000000100200000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 32 "" 16384 3232
#last_grid gridRef13x476 runRef13x476

namespace Ref13x476
def rule := Lift.literal 149 [11, 24, 37, 50, 63, 77, 80, 81, 83, 84, 85, 86, 89, 92, 101, 105, 117, 130, 143]
def split : Second.Split 11 := ⟨3,9,8,5,0,3,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-25,-10),.south⟩
def schedule := 0xc00d00e00f01001100000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00000100200300000100200300400500600700800000100200000100200000000000000100000000100200000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 150 schedule :=
  Lift.checked (k:=149) (rs:=[11, 24, 37, 50, 63, 77, 80, 81, 83, 84, 85, 86, 89, 92, 101, 105, 117, 130, 143]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=149) (rs:=[11, 24, 37, 50, 63, 77, 80, 81, 83, 84, 85, 86, 89, 92, 101, 105, 117, 130, 143]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 150 schedule 3232 (start 32) gridRef13x476 := runRef13x476

theorem grid : Lift.gate 150 13 32 frame split 38113
    (Carrier.stop 150 schedule gridRef13x476) = true := by decide +kernel

theorem entered : Lift.Entry rule 38113 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-28,-11,40,30⟩ 149 32 38113
    (Carrier.stop 150 schedule gridRef13x476) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 38113 ≤ 149 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 38113 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 105 [11, 24, 37, 50, 63, 77, 80, 81, 83, 84, 85, 86, 89, 92, 101, 105]

theorem transferred : RawEntry witness split 38113 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 38113 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 38113 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=38113) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (38113+i)) 972 (-2,-2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=38113) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 149 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 38113 frame ∧
      Highway (fun i => orbit v (38113+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=149) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x476
