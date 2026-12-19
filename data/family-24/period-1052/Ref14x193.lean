import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef14x193 202 0xd00000100200000100000000100200300000100200000000000100200300400000100200000000100200000000000000000100200300400500000000100200000100200300000100000000000000100200000100200000100200000000000100200300000100000000100200000100000000100200300000100200000100200000000100200300000000100000100000000100200300000000100000100200000000000000100200300400500600700000100000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 31 "" 16384 10166
#last_grid gridRef14x193 runRef14x193

namespace Ref14x193
def rule := Lift.literal 201 [12, 26, 40, 54, 68, 81, 82, 84, 92, 93, 94, 95, 98, 100, 101, 105, 106, 108, 110, 111, 115, 116, 119, 122, 126, 127, 129, 132, 133, 135, 139, 140, 141, 144, 147, 150, 151, 152, 153, 155, 159, 162, 163, 169, 170, 171, 172, 173, 176, 177, 180, 185, 186, 187, 190, 194, 195, 197, 200]
def split : Second.Split 12 := ⟨8,7,1,1,3,11,rfl,rfl,rfl⟩
def frame : Frame := ⟨(19,-7),.east⟩
def schedule := 0xd00000100200000100000000100200300000100200000000000100200300400000100200000000100200000000000000000100200300400500000000100200000100200300000100000000000000100200000100200000100200000000000100200300000100000000100200000100000000100200300000100200000100200000000100200300000000100000100000000100200300000000100000100200000000000000100200300400500600700000100000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 202 schedule :=
  Lift.checked (k:=201) (rs:=[12, 26, 40, 54, 68, 81, 82, 84, 92, 93, 94, 95, 98, 100, 101, 105, 106, 108, 110, 111, 115, 116, 119, 122, 126, 127, 129, 132, 133, 135, 139, 140, 141, 144, 147, 150, 151, 152, 153, 155, 159, 162, 163, 169, 170, 171, 172, 173, 176, 177, 180, 185, 186, 187, 190, 194, 195, 197, 200]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=201) (rs:=[12, 26, 40, 54, 68, 81, 82, 84, 92, 93, 94, 95, 98, 100, 101, 105, 106, 108, 110, 111, 115, 116, 119, 122, 126, 127, 129, 132, 133, 135, 139, 140, 141, 144, 147, 150, 151, 152, 153, 155, 159, 162, 163, 169, 170, 171, 172, 173, 176, 177, 180, 185, 186, 187, 190, 194, 195, 197, 200]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 202 schedule 10166 (start 31) gridRef14x193 := runRef14x193

theorem grid : Lift.gate 202 27 31 frame split 76782
    (Carrier.stop 202 schedule gridRef14x193) = true := by decide +kernel

theorem entered : Lift.Entry rule 76782 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-27,-22,48,41⟩ 201 31 76782
    (Carrier.stop 202 schedule gridRef14x193) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 76782 ≤ 201 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 76782 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 200 [12, 26, 40, 54, 68, 81, 82, 84, 92, 93, 94, 95, 98, 100, 101, 105, 106, 108, 110, 111, 115, 116, 119, 122, 126, 127, 129, 132, 133, 135, 139, 140, 141, 144, 147, 150, 151, 152, 153, 155, 159, 162, 163, 169, 170, 171, 172, 173, 176, 177, 180, 185, 186, 187, 190, 194, 195, 197, 200]

theorem transferred : RawEntry witness split 76782 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 76782 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 76782 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=76782) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (76782+i)) 1052 (2,-2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=76782) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 201 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 76782 frame ∧
      Highway (fun i => orbit v (76782+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=201) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref14x193
