import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x447 189 0xc00000100200300400000100000000100200000100200300400000000100000100000100000000000100200000100200000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00000100000000000000000000000000100000000000100200000100200300400500600700800000100000000100000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 23 "" 16384 8182
#last_grid gridRef13x447 runRef13x447

namespace Ref13x447
def rule := Lift.literal 188 [11, 24, 37, 50, 63, 75, 77, 78, 80, 89, 92, 93, 94, 96, 97, 98, 99, 100, 101, 102, 103, 105, 117, 130, 143, 156, 159, 162, 163, 164, 166, 168, 170, 171, 176, 179, 180, 182, 187]
def split : Second.Split 11 := ⟨3,7,3,5,2,8,rfl,rfl,rfl⟩
def frame : Frame := ⟨(9,-23),.east⟩
def schedule := 0xc00000100200300400000100000000100200000100200300400000000100000100000100000000000100200000100200000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00000100000000000000000000000000100000000000100200000100200300400500600700800000100000000100000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 189 schedule :=
  Lift.checked (k:=188) (rs:=[11, 24, 37, 50, 63, 75, 77, 78, 80, 89, 92, 93, 94, 96, 97, 98, 99, 100, 101, 102, 103, 105, 117, 130, 143, 156, 159, 162, 163, 164, 166, 168, 170, 171, 176, 179, 180, 182, 187]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=188) (rs:=[11, 24, 37, 50, 63, 75, 77, 78, 80, 89, 92, 93, 94, 96, 97, 98, 99, 100, 101, 102, 103, 105, 117, 130, 143, 156, 159, 162, 163, 164, 166, 168, 170, 171, 176, 179, 180, 182, 187]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 189 schedule 8182 (start 23) gridRef13x447 := runRef13x447

theorem grid : Lift.gate 189 16 23 frame split 68062
    (Carrier.stop 189 schedule gridRef13x447) = true := by decide +kernel

theorem entered : Lift.Entry rule 68062 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-19,-27,35,47⟩ 188 23 68062
    (Carrier.stop 189 schedule gridRef13x447) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 68062 ≤ 188 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 68062 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 187 [11, 24, 37, 50, 63, 75, 77, 78, 80, 89, 92, 93, 94, 96, 97, 98, 99, 100, 101, 102, 103, 105, 117, 130, 143, 156, 159, 162, 163, 164, 166, 168, 170, 171, 176, 179, 180, 182, 187]

theorem transferred : RawEntry witness split 68062 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 68062 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 68062 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=68062) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (68062+i)) 972 (2,-2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=68062) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 188 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 68062 frame ∧
      Highway (fun i => orbit v (68062+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=188) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x447
