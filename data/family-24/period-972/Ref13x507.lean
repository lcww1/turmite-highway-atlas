import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x507 236 0xc00d00e00f01001100000100000100200300400000100200300000000000100000000000000000100000000100000000000000100000000100200300000000100200300400500000100200300000100000100200300400000100200300000100200000100000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100000100200300400500600000000000000100000100200000100000000100200300400500000000100000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 28 "" 16384 8476
#last_grid gridRef13x507 runRef13x507

namespace Ref13x507
def rule := Lift.literal 235 [11, 24, 37, 50, 63, 75, 77, 78, 84, 85, 87, 90, 92, 93, 94, 95, 102, 104, 117, 130, 143, 156, 168, 170, 173, 177, 182, 184, 188, 194, 195, 199, 200, 202, 203, 204, 205, 207, 208, 210, 211, 212, 213, 214, 216, 217, 218, 222, 227, 229]
def split : Second.Split 11 := ⟨4,2,3,4,7,8,rfl,rfl,rfl⟩
def frame : Frame := ⟨(19,-17),.east⟩
def schedule := 0xc00d00e00f01001100000100000100200300400000100200300000000000100000000000000000100000000100000000000000100000000100200300000000100200300400500000100200300000100000100200300400000100200300000100200000100000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100000100200300400500600000000000000100000100200000100000000100200300400500000000100000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 236 schedule :=
  Lift.checked (k:=235) (rs:=[11, 24, 37, 50, 63, 75, 77, 78, 84, 85, 87, 90, 92, 93, 94, 95, 102, 104, 117, 130, 143, 156, 168, 170, 173, 177, 182, 184, 188, 194, 195, 199, 200, 202, 203, 204, 205, 207, 208, 210, 211, 212, 213, 214, 216, 217, 218, 222, 227, 229]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=235) (rs:=[11, 24, 37, 50, 63, 75, 77, 78, 84, 85, 87, 90, 92, 93, 94, 95, 102, 104, 117, 130, 143, 156, 168, 170, 173, 177, 182, 184, 188, 194, 195, 199, 200, 202, 203, 204, 205, 207, 208, 210, 211, 212, 213, 214, 216, 217, 218, 222, 227, 229]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 236 schedule 8476 (start 28) gridRef13x507 := runRef13x507

theorem grid : Lift.gate 236 19 28 frame split 80614
    (Carrier.stop 236 schedule gridRef13x507) = true := by decide +kernel

theorem entered : Lift.Entry rule 80614 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-24,-24,45,51⟩ 235 28 80614
    (Carrier.stop 236 schedule gridRef13x507) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 80614 ≤ 235 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 80614 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 229 [11, 24, 37, 50, 63, 75, 77, 78, 84, 85, 87, 90, 92, 93, 94, 95, 102, 104, 117, 130, 143, 156, 168, 170, 173, 177, 182, 184, 188, 194, 195, 199, 200, 202, 203, 204, 205, 207, 208, 210, 211, 212, 213, 214, 216, 217, 218, 222, 227, 229]

theorem transferred : RawEntry witness split 80614 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 80614 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 80614 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=80614) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (80614+i)) 972 (2,-2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=80614) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 235 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 80614 frame ∧
      Highway (fun i => orbit v (80614+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=235) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x507
