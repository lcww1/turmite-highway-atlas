import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef14x326 168 0xd00000100200000000100000100000000000000000100000100000000100000100000100000100200000000100000000000000000100000100000000100200000000000100000000100200300000000000100200000000100000100000000100200300000000100000100200000000000000100200300400500600700000100000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 11 "" 16384 2782
#last_grid gridRef14x326 runRef14x326

namespace Ref14x326
def rule := Lift.literal 167 [12, 26, 40, 54, 68, 81, 82, 84, 92, 93, 94, 95, 98, 100, 101, 105, 106, 108, 110, 111, 114, 115, 116, 120, 121, 123, 124, 125, 128, 129, 131, 133, 134, 135, 136, 137, 139, 140, 143, 145, 147, 149, 150, 152, 154, 155, 156, 157, 158, 160, 162, 163, 166]
def split : Second.Split 12 := ⟨7,7,11,2,3,1,rfl,rfl,rfl⟩
def frame : Frame := ⟨(21,-5),.east⟩
def schedule := 0xd00000100200000000100000100000000000000000100000100000000100000100000100000100200000000100000000000000000100000100000000100200000000000100000000100200300000000000100200000000100000100000000100200300000000100000100200000000000000100200300400500600700000100000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 168 schedule :=
  Lift.checked (k:=167) (rs:=[12, 26, 40, 54, 68, 81, 82, 84, 92, 93, 94, 95, 98, 100, 101, 105, 106, 108, 110, 111, 114, 115, 116, 120, 121, 123, 124, 125, 128, 129, 131, 133, 134, 135, 136, 137, 139, 140, 143, 145, 147, 149, 150, 152, 154, 155, 156, 157, 158, 160, 162, 163, 166]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=167) (rs:=[12, 26, 40, 54, 68, 81, 82, 84, 92, 93, 94, 95, 98, 100, 101, 105, 106, 108, 110, 111, 114, 115, 116, 120, 121, 123, 124, 125, 128, 129, 131, 133, 134, 135, 136, 137, 139, 140, 143, 145, 147, 149, 150, 152, 154, 155, 156, 157, 158, 160, 162, 163, 166]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 168 schedule 2782 (start 11) gridRef14x326 := runRef14x326

theorem grid : Lift.gate 168 27 11 frame split 32338
    (Carrier.stop 168 schedule gridRef14x326) = true := by decide +kernel

theorem entered : Lift.Entry rule 32338 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-7,-20,30,34⟩ 167 11 32338
    (Carrier.stop 168 schedule gridRef14x326) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 32338 ≤ 167 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 32338 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 166 [12, 26, 40, 54, 68, 81, 82, 84, 92, 93, 94, 95, 98, 100, 101, 105, 106, 108, 110, 111, 114, 115, 116, 120, 121, 123, 124, 125, 128, 129, 131, 133, 134, 135, 136, 137, 139, 140, 143, 145, 147, 149, 150, 152, 154, 155, 156, 157, 158, 160, 162, 163, 166]

theorem transferred : RawEntry witness split 32338 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 32338 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 32338 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=32338) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (32338+i)) 1052 (2,-2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=32338) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 167 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 32338 frame ∧
      Highway (fun i => orbit v (32338+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=167) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref14x326
