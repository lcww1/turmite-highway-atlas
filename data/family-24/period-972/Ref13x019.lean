import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x019 173 0xc00d00e00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00000000100200300400000000100200300400000000100200300000000100200000000000000000100200300400000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 23 "" 16384 7201
#last_grid gridRef13x019 runRef13x019

namespace Ref13x019
def rule := Lift.literal 172 [11, 24, 37, 50, 63, 75, 80, 81, 82, 83, 84, 87, 88, 92, 93, 98, 99, 104, 105, 117, 130, 143, 156, 169]
def split : Second.Split 11 := ⟨0,1,7,8,8,4,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-16,-17),.south⟩
def schedule := 0xc00d00e00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00000000100200300400000000100200300400000000100200300000000100200000000000000000100200300400000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 173 schedule :=
  Lift.checked (k:=172) (rs:=[11, 24, 37, 50, 63, 75, 80, 81, 82, 83, 84, 87, 88, 92, 93, 98, 99, 104, 105, 117, 130, 143, 156, 169]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=172) (rs:=[11, 24, 37, 50, 63, 75, 80, 81, 82, 83, 84, 87, 88, 92, 93, 98, 99, 104, 105, 117, 130, 143, 156, 169]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 173 schedule 7201 (start 23) gridRef13x019 := runRef13x019

theorem grid : Lift.gate 173 15 23 frame split 65407
    (Carrier.stop 173 schedule gridRef13x019) = true := by decide +kernel

theorem entered : Lift.Entry rule 65407 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-19,-20,39,41⟩ 172 23 65407
    (Carrier.stop 173 schedule gridRef13x019) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 65407 ≤ 172 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 65407 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 105 [11, 24, 37, 50, 63, 75, 80, 81, 82, 83, 84, 87, 88, 92, 93, 98, 99, 104, 105]

theorem transferred : RawEntry witness split 65407 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 65407 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 65407 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=65407) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (65407+i)) 972 (-2,-2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=65407) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 172 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 65407 frame ∧
      Highway (fun i => orbit v (65407+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=172) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x019
