import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x334 148 0xc00d00e00f00000000000000000100000000100000100200300400500000000000100200000100000100200300000000000000100200300400500600700800000100000100200300000100000000100200300000000100000100200000000000100200300400500600000000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 11 "" 16384 1573
#last_grid gridRef13x334 runRef13x334

namespace Ref13x334
def rule := Lift.literal 147 [11, 24, 37, 50, 63, 75, 76, 77, 84, 85, 86, 89, 91, 92, 96, 97, 99, 103, 105, 114, 115, 116, 117, 121, 123, 126, 127, 128, 134, 136, 137, 139, 140, 141, 142, 143]
def split : Second.Split 11 := ⟨2,7,10,6,2,1,rfl,rfl,rfl⟩
def frame : Frame := ⟨(18,-6),.east⟩
def schedule := 0xc00d00e00f00000000000000000100000000100000100200300400500000000000100200000100000100200300000000000000100200300400500600700800000100000100200300000100000000100200300000000100000100200000000000100200300400500600000000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 148 schedule :=
  Lift.checked (k:=147) (rs:=[11, 24, 37, 50, 63, 75, 76, 77, 84, 85, 86, 89, 91, 92, 96, 97, 99, 103, 105, 114, 115, 116, 117, 121, 123, 126, 127, 128, 134, 136, 137, 139, 140, 141, 142, 143]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=147) (rs:=[11, 24, 37, 50, 63, 75, 76, 77, 84, 85, 86, 89, 91, 92, 96, 97, 99, 103, 105, 114, 115, 116, 117, 121, 123, 126, 127, 128, 134, 136, 137, 139, 140, 141, 142, 143]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 148 schedule 1573 (start 11) gridRef13x334 := runRef13x334

theorem grid : Lift.gate 148 23 11 frame split 19500
    (Carrier.stop 148 schedule gridRef13x334) = true := by decide +kernel

theorem entered : Lift.Entry rule 19500 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-7,-17,27,27⟩ 147 11 19500
    (Carrier.stop 148 schedule gridRef13x334) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 19500 ≤ 147 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 19500 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 143 [11, 24, 37, 50, 63, 75, 76, 77, 84, 85, 86, 89, 91, 92, 96, 97, 99, 103, 105, 114, 115, 116, 117, 121, 123, 126, 127, 128, 134, 136, 137, 139, 140, 141, 142, 143]

theorem transferred : RawEntry witness split 19500 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 19500 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 19500 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=19500) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (19500+i)) 972 (2,-2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=19500) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 147 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 19500 frame ∧
      Highway (fun i => orbit v (19500+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=147) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x334
