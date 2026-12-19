import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x124 245 0xc00d00e00000100200000100000100000000000100200000100000100000100000100200000000100000000100000000100000100200000100200000000100000000100200300400500600000000100000100000000000000000100000100000000100000000100200300400500600700000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00000000000100200300400500600700000100000100000100000100000100000000100000100200000000100000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 22 "" 16384 11389
#last_grid gridRef13x124 runRef13x124

namespace Ref13x124
def rule := Lift.literal 244 [11, 24, 37, 50, 63, 75, 76, 78, 79, 82, 84, 85, 87, 89, 91, 93, 95, 103, 104, 105, 117, 130, 143, 156, 169, 177, 178, 180, 181, 183, 185, 186, 187, 188, 189, 191, 193, 194, 201, 202, 204, 205, 208, 211, 213, 214, 216, 217, 219, 220, 223, 225, 227, 229, 232, 233, 234, 236, 238, 241]
def split : Second.Split 11 := ⟨7,9,7,1,0,4,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-13,21),.west⟩
def schedule := 0xc00d00e00000100200000100000100000000000100200000100000100000100000100200000000100000000100000000100000100200000100200000000100000000100200300400500600000000100000100000000000000000100000100000000100000000100200300400500600700000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00000000000100200300400500600700000100000100000100000100000100000000100000100200000000100000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 245 schedule :=
  Lift.checked (k:=244) (rs:=[11, 24, 37, 50, 63, 75, 76, 78, 79, 82, 84, 85, 87, 89, 91, 93, 95, 103, 104, 105, 117, 130, 143, 156, 169, 177, 178, 180, 181, 183, 185, 186, 187, 188, 189, 191, 193, 194, 201, 202, 204, 205, 208, 211, 213, 214, 216, 217, 219, 220, 223, 225, 227, 229, 232, 233, 234, 236, 238, 241]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=244) (rs:=[11, 24, 37, 50, 63, 75, 76, 78, 79, 82, 84, 85, 87, 89, 91, 93, 95, 103, 104, 105, 117, 130, 143, 156, 169, 177, 178, 180, 181, 183, 185, 186, 187, 188, 189, 191, 193, 194, 201, 202, 204, 205, 208, 211, 213, 214, 216, 217, 219, 220, 223, 225, 227, 229, 232, 233, 234, 236, 238, 241]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 245 schedule 11389 (start 22) gridRef13x124 := runRef13x124

theorem grid : Lift.gate 245 15 22 frame split 101546
    (Carrier.stop 245 schedule gridRef13x124) = true := by decide +kernel

theorem entered : Lift.Entry rule 101546 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-18,-26,47,51⟩ 244 22 101546
    (Carrier.stop 245 schedule gridRef13x124) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 101546 ≤ 244 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 101546 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 241 [11, 24, 37, 50, 63, 75, 76, 78, 79, 82, 84, 85, 87, 89, 91, 93, 95, 103, 104, 105, 117, 130, 143, 156, 169, 177, 178, 180, 181, 183, 185, 186, 187, 188, 189, 191, 193, 194, 201, 202, 204, 205, 208, 211, 213, 214, 216, 217, 219, 220, 223, 225, 227, 229, 232, 233, 234, 236, 238, 241]

theorem transferred : RawEntry witness split 101546 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 101546 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 101546 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=101546) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (101546+i)) 972 (-2,2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=101546) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 244 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 101546 frame ∧
      Highway (fun i => orbit v (101546+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=244) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x124
