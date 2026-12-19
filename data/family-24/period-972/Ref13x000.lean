import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x000 155 0xc00d00000100200000000100000100200300400000100200000000100000100000100200300000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400000000000000100200300000000000100200300000000100200300000000100200300000000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 13 "" 16384 3399
#last_grid gridRef13x000 runRef13x000

namespace Ref13x000
def rule := Lift.literal 154 [11, 24, 37, 50, 63, 75, 76, 77, 81, 82, 86, 87, 91, 92, 93, 97, 98, 99, 100, 105, 117, 128, 129, 133, 135, 137, 138, 141, 146, 148, 149, 152]
def split : Second.Split 11 := ⟨8,9,11,0,0,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(20,-8),.east⟩
def schedule := 0xc00d00000100200000000100000100200300400000100200000000100000100000100200300000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400000000000000100200300000000000100200300000000100200300000000100200300000000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 155 schedule :=
  Lift.checked (k:=154) (rs:=[11, 24, 37, 50, 63, 75, 76, 77, 81, 82, 86, 87, 91, 92, 93, 97, 98, 99, 100, 105, 117, 128, 129, 133, 135, 137, 138, 141, 146, 148, 149, 152]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=154) (rs:=[11, 24, 37, 50, 63, 75, 76, 77, 81, 82, 86, 87, 91, 92, 93, 97, 98, 99, 100, 105, 117, 128, 129, 133, 135, 137, 138, 141, 146, 148, 149, 152]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 155 schedule 3399 (start 13) gridRef13x000 := runRef13x000

theorem grid : Lift.gate 155 21 13 frame split 37780
    (Carrier.stop 155 schedule gridRef13x000) = true := by decide +kernel

theorem entered : Lift.Entry rule 37780 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-9,-17,31,45⟩ 154 13 37780
    (Carrier.stop 155 schedule gridRef13x000) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 37780 ≤ 154 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 37780 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 152 [11, 24, 37, 50, 63, 75, 76, 77, 81, 82, 86, 87, 91, 92, 93, 97, 98, 99, 100, 105, 117, 128, 129, 133, 135, 137, 138, 141, 146, 148, 149, 152]

theorem transferred : RawEntry witness split 37780 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 37780 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 37780 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=37780) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (37780+i)) 972 (2,-2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=37780) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 154 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 37780 frame ∧
      Highway (fun i => orbit v (37780+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=154) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x000
