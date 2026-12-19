import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x333 124 0xc00d00e00f00000000000000100000000100200300400500600700000100000100000000100200000000100000000000100200300000100200300000000000100000100200300000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 17 "" 16384 2367
#last_grid gridRef13x333 runRef13x333

namespace Ref13x333
def rule := Lift.literal 123 [11, 24, 37, 50, 63, 75, 76, 80, 82, 83, 84, 88, 92, 93, 94, 96, 97, 100, 101, 103, 105, 113, 114, 116, 117, 118, 119]
def split : Second.Split 11 := ⟨6,2,2,2,7,9,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-6,-11),.south⟩
def schedule := 0xc00d00e00f00000000000000100000000100200300400500600700000100000100000000100200000000100000000000100200300000100200300000000000100000100200300000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 124 schedule :=
  Lift.checked (k:=123) (rs:=[11, 24, 37, 50, 63, 75, 76, 80, 82, 83, 84, 88, 92, 93, 94, 96, 97, 100, 101, 103, 105, 113, 114, 116, 117, 118, 119]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=123) (rs:=[11, 24, 37, 50, 63, 75, 76, 80, 82, 83, 84, 88, 92, 93, 94, 96, 97, 100, 101, 103, 105, 113, 114, 116, 117, 118, 119]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 124 schedule 2367 (start 17) gridRef13x333 := runRef13x333

theorem grid : Lift.gate 124 13 17 frame split 22031
    (Carrier.stop 124 schedule gridRef13x333) = true := by decide +kernel

theorem entered : Lift.Entry rule 22031 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-13,-12,26,25⟩ 123 17 22031
    (Carrier.stop 124 schedule gridRef13x333) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 22031 ≤ 123 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 22031 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 119 [11, 24, 37, 50, 63, 75, 76, 80, 82, 83, 84, 88, 92, 93, 94, 96, 97, 100, 101, 103, 105, 113, 114, 116, 117, 118, 119]

theorem transferred : RawEntry witness split 22031 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 22031 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 22031 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=22031) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (22031+i)) 972 (-2,-2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=22031) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 123 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 22031 frame ∧
      Highway (fun i => orbit v (22031+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=123) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x333
