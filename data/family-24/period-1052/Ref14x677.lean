import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef14x677 200 0xd00e00f00000100000100000100000000100200000100000000100000100000000100200000000100000100200300400500600700000100200300000100200300400500000100200000100000100000100000100000100200000000100000000000000000100000100000000100200000000000100000000100200300000000000100200000000100000100000000100200300000000100000100200000000000000100200300400500600700000100000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 12 "" 16384 5397
#last_grid gridRef14x677 runRef14x677

namespace Ref14x677
def rule := Lift.literal 199 [12, 26, 40, 54, 68, 81, 82, 84, 92, 93, 94, 95, 98, 100, 101, 105, 106, 108, 110, 111, 114, 115, 116, 120, 121, 123, 124, 125, 128, 129, 131, 133, 134, 135, 136, 137, 139, 140, 143, 145, 147, 149, 151, 154, 160, 164, 172, 174, 175, 178, 179, 181, 183, 184, 186, 189, 190, 192, 194, 196]
def split : Second.Split 12 := ⟨4,8,1,5,2,11,rfl,rfl,rfl⟩
def frame : Frame := ⟨(24,-8),.east⟩
def schedule := 0xd00e00f00000100000100000100000000100200000100000000100000100000000100200000000100000100200300400500600700000100200300000100200300400500000100200000100000100000100000100000100200000000100000000000000000100000100000000100200000000000100000000100200300000000000100200000000100000100000000100200300000000100000100200000000000000100200300400500600700000100000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 200 schedule :=
  Lift.checked (k:=199) (rs:=[12, 26, 40, 54, 68, 81, 82, 84, 92, 93, 94, 95, 98, 100, 101, 105, 106, 108, 110, 111, 114, 115, 116, 120, 121, 123, 124, 125, 128, 129, 131, 133, 134, 135, 136, 137, 139, 140, 143, 145, 147, 149, 151, 154, 160, 164, 172, 174, 175, 178, 179, 181, 183, 184, 186, 189, 190, 192, 194, 196]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=199) (rs:=[12, 26, 40, 54, 68, 81, 82, 84, 92, 93, 94, 95, 98, 100, 101, 105, 106, 108, 110, 111, 114, 115, 116, 120, 121, 123, 124, 125, 128, 129, 131, 133, 134, 135, 136, 137, 139, 140, 143, 145, 147, 149, 151, 154, 160, 164, 172, 174, 175, 178, 179, 181, 183, 184, 186, 189, 190, 192, 194, 196]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 200 schedule 5397 (start 12) gridRef14x677 := runRef14x677

theorem grid : Lift.gate 200 19 12 frame split 48408
    (Carrier.stop 200 schedule gridRef14x677) = true := by decide +kernel

theorem entered : Lift.Entry rule 48408 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-8,-15,35,34⟩ 199 12 48408
    (Carrier.stop 200 schedule gridRef14x677) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 48408 ≤ 199 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 48408 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 196 [12, 26, 40, 54, 68, 81, 82, 84, 92, 93, 94, 95, 98, 100, 101, 105, 106, 108, 110, 111, 114, 115, 116, 120, 121, 123, 124, 125, 128, 129, 131, 133, 134, 135, 136, 137, 139, 140, 143, 145, 147, 149, 151, 154, 160, 164, 172, 174, 175, 178, 179, 181, 183, 184, 186, 189, 190, 192, 194, 196]

theorem transferred : RawEntry witness split 48408 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 48408 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 48408 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=48408) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (48408+i)) 1052 (2,-2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=48408) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 199 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 48408 frame ∧
      Highway (fun i => orbit v (48408+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=199) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref14x677
