import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x044 214 0xc00d00000100200300000100200300400500600000100200300400000000100000000000100000100200000100000100000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00000100200300000100200300400500600000100200300400000000100000000000100000100200000100000100000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 23 "" 16384 10021
#last_grid gridRef13x044 runRef13x044

namespace Ref13x044
def rule := Lift.literal 213 [11, 24, 37, 50, 63, 75, 77, 79, 82, 84, 85, 86, 88, 89, 94, 101, 105, 117, 130, 143, 156, 169, 181, 183, 185, 188, 190, 191, 192, 194, 195, 200, 207, 211]
def split : Second.Split 11 := ⟨0,3,8,8,6,3,rfl,rfl,rfl⟩
def frame : Frame := ⟨(18,-12),.east⟩
def schedule := 0xc00d00000100200300000100200300400500600000100200300400000000100000000000100000100200000100000100000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00000100200300000100200300400500600000100200300400000000100000000000100000100200000100000100000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 214 schedule :=
  Lift.checked (k:=213) (rs:=[11, 24, 37, 50, 63, 75, 77, 79, 82, 84, 85, 86, 88, 89, 94, 101, 105, 117, 130, 143, 156, 169, 181, 183, 185, 188, 190, 191, 192, 194, 195, 200, 207, 211]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=213) (rs:=[11, 24, 37, 50, 63, 75, 77, 79, 82, 84, 85, 86, 88, 89, 94, 101, 105, 117, 130, 143, 156, 169, 181, 183, 185, 188, 190, 191, 192, 194, 195, 200, 207, 211]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 214 schedule 10021 (start 23) gridRef13x044 := runRef13x044

theorem grid : Lift.gate 214 20 23 frame split 92868
    (Carrier.stop 214 schedule gridRef13x044) = true := by decide +kernel

theorem entered : Lift.Entry rule 92868 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-19,-20,47,51⟩ 213 23 92868
    (Carrier.stop 214 schedule gridRef13x044) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 92868 ≤ 213 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 92868 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 105 [11, 24, 37, 50, 63, 75, 77, 79, 82, 84, 85, 86, 88, 89, 94, 101, 105]

theorem transferred : RawEntry witness split 92868 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 92868 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 92868 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=92868) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (92868+i)) 972 (2,-2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=92868) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 213 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 92868 frame ∧
      Highway (fun i => orbit v (92868+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=213) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x044
