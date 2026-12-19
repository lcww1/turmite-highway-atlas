import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef14x599 183 0xd00e00000100200000100200300000100000000100200300400500000100200000000000000100000000000000000100000000000000100200300400500000000000100200000000100000100000100000000100200000000000100000000100200300000000000100200000000100000100000000100200300000000100000100200000000000000100200300400500600700000100000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 19 "" 16384 7359
#last_grid gridRef14x599 runRef14x599

namespace Ref14x599
def rule := Lift.literal 182 [12, 26, 40, 54, 68, 81, 82, 84, 92, 93, 94, 95, 98, 100, 101, 105, 106, 108, 110, 111, 114, 115, 116, 120, 121, 123, 124, 125, 128, 129, 131, 133, 135, 136, 139, 140, 141, 147, 148, 149, 150, 152, 153, 154, 155, 156, 158, 159, 160, 161, 164, 170, 171, 173, 177, 180]
def split : Second.Split 12 := ⟨4,2,1,5,8,11,rfl,rfl,rfl⟩
def frame : Frame := ⟨(24,-8),.east⟩
def schedule := 0xd00e00000100200000100200300000100000000100200300400500000100200000000000000100000000000000000100000000000000100200300400500000000000100200000000100000100000100000000100200000000000100000000100200300000000000100200000000100000100000000100200300000000100000100200000000000000100200300400500600700000100000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 183 schedule :=
  Lift.checked (k:=182) (rs:=[12, 26, 40, 54, 68, 81, 82, 84, 92, 93, 94, 95, 98, 100, 101, 105, 106, 108, 110, 111, 114, 115, 116, 120, 121, 123, 124, 125, 128, 129, 131, 133, 135, 136, 139, 140, 141, 147, 148, 149, 150, 152, 153, 154, 155, 156, 158, 159, 160, 161, 164, 170, 171, 173, 177, 180]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=182) (rs:=[12, 26, 40, 54, 68, 81, 82, 84, 92, 93, 94, 95, 98, 100, 101, 105, 106, 108, 110, 111, 114, 115, 116, 120, 121, 123, 124, 125, 128, 129, 131, 133, 135, 136, 139, 140, 141, 147, 148, 149, 150, 152, 153, 154, 155, 156, 158, 159, 160, 161, 164, 170, 171, 173, 177, 180]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 183 schedule 7359 (start 19) gridRef14x599 := runRef14x599

theorem grid : Lift.gate 183 17 19 frame split 67668
    (Carrier.stop 183 schedule gridRef14x599) = true := by decide +kernel

theorem entered : Lift.Entry rule 67668 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-15,-13,41,38⟩ 182 19 67668
    (Carrier.stop 183 schedule gridRef14x599) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 67668 ≤ 182 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 67668 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 180 [12, 26, 40, 54, 68, 81, 82, 84, 92, 93, 94, 95, 98, 100, 101, 105, 106, 108, 110, 111, 114, 115, 116, 120, 121, 123, 124, 125, 128, 129, 131, 133, 135, 136, 139, 140, 141, 147, 148, 149, 150, 152, 153, 154, 155, 156, 158, 159, 160, 161, 164, 170, 171, 173, 177, 180]

theorem transferred : RawEntry witness split 67668 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 67668 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 67668 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=67668) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (67668+i)) 1052 (2,-2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=67668) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 182 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 67668 frame ∧
      Highway (fun i => orbit v (67668+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=182) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref14x599
