import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x227 136 0xc00d00e00f01000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00000100200300000000000100200000100000100000000100200300000000000000100200000100200300400500000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 14 "" 16384 1866
#last_grid gridRef13x227 runRef13x227

namespace Ref13x227
def rule := Lift.literal 135 [11, 24, 37, 50, 63, 75, 81, 84, 85, 86, 87, 91, 92, 94, 96, 99, 100, 101, 105, 117, 130]
def split : Second.Split 11 := ⟨7,1,0,1,8,11,rfl,rfl,rfl⟩
def frame : Frame := ⟨(1,-16),.south⟩
def schedule := 0xc00d00e00f01000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00000100200300000000000100200000100000100000000100200300000000000000100200000100200300400500000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 136 schedule :=
  Lift.checked (k:=135) (rs:=[11, 24, 37, 50, 63, 75, 81, 84, 85, 86, 87, 91, 92, 94, 96, 99, 100, 101, 105, 117, 130]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=135) (rs:=[11, 24, 37, 50, 63, 75, 81, 84, 85, 86, 87, 91, 92, 94, 96, 99, 100, 101, 105, 117, 130]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 136 schedule 1866 (start 14) gridRef13x227 := runRef13x227

theorem grid : Lift.gate 136 13 14 frame split 21417
    (Carrier.stop 136 schedule gridRef13x227) = true := by decide +kernel

theorem entered : Lift.Entry rule 21417 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-10,-17,24,30⟩ 135 14 21417
    (Carrier.stop 136 schedule gridRef13x227) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 21417 ≤ 135 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 21417 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 105 [11, 24, 37, 50, 63, 75, 81, 84, 85, 86, 87, 91, 92, 94, 96, 99, 100, 101, 105]

theorem transferred : RawEntry witness split 21417 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 21417 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 21417 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=21417) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (21417+i)) 972 (-2,-2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=21417) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 135 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 21417 frame ∧
      Highway (fun i => orbit v (21417+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=135) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x227
