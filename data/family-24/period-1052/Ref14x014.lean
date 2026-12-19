import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef14x014 168 0xd00000000000000100200300000000100000000000000000000100200000000100000100000100200000000100000000000000000100000100000000100200000000000100000000100200300000000000100200000000100000100000000100200300000000100000100200000000000000100200300400500600700000100000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 11 "" 16384 3014
#last_grid gridRef14x014 runRef14x014

namespace Ref14x014
def rule := Lift.literal 167 [12, 26, 40, 54, 68, 81, 82, 84, 92, 93, 94, 95, 98, 100, 101, 105, 106, 108, 110, 111, 114, 115, 116, 120, 121, 123, 124, 125, 128, 129, 131, 133, 134, 135, 136, 137, 139, 140, 143, 145, 147, 148, 151, 152, 153, 154, 155, 156, 158, 159, 163, 164, 165, 166]
def split : Second.Split 12 := ⟨9,9,11,0,1,1,rfl,rfl,rfl⟩
def frame : Frame := ⟨(21,-5),.east⟩
def schedule := 0xd00000000000000100200300000000100000000000000000000100200000000100000100000100200000000100000000000000000100000100000000100200000000000100000000100200300000000000100200000000100000100000000100200300000000100000100200000000000000100200300400500600700000100000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 168 schedule :=
  Lift.checked (k:=167) (rs:=[12, 26, 40, 54, 68, 81, 82, 84, 92, 93, 94, 95, 98, 100, 101, 105, 106, 108, 110, 111, 114, 115, 116, 120, 121, 123, 124, 125, 128, 129, 131, 133, 134, 135, 136, 137, 139, 140, 143, 145, 147, 148, 151, 152, 153, 154, 155, 156, 158, 159, 163, 164, 165, 166]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=167) (rs:=[12, 26, 40, 54, 68, 81, 82, 84, 92, 93, 94, 95, 98, 100, 101, 105, 106, 108, 110, 111, 114, 115, 116, 120, 121, 123, 124, 125, 128, 129, 131, 133, 134, 135, 136, 137, 139, 140, 143, 145, 147, 148, 151, 152, 153, 154, 155, 156, 158, 159, 163, 164, 165, 166]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 168 schedule 3014 (start 11) gridRef14x014 := runRef14x014

theorem grid : Lift.gate 168 27 11 frame split 33370
    (Carrier.stop 168 schedule gridRef14x014) = true := by decide +kernel

theorem entered : Lift.Entry rule 33370 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-7,-20,30,34⟩ 167 11 33370
    (Carrier.stop 168 schedule gridRef14x014) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 33370 ≤ 167 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 33370 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 166 [12, 26, 40, 54, 68, 81, 82, 84, 92, 93, 94, 95, 98, 100, 101, 105, 106, 108, 110, 111, 114, 115, 116, 120, 121, 123, 124, 125, 128, 129, 131, 133, 134, 135, 136, 137, 139, 140, 143, 145, 147, 148, 151, 152, 153, 154, 155, 156, 158, 159, 163, 164, 165, 166]

theorem transferred : RawEntry witness split 33370 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 33370 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 33370 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=33370) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (33370+i)) 1052 (2,-2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=33370) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 167 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 33370 frame ∧
      Highway (fun i => orbit v (33370+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=167) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref14x014
