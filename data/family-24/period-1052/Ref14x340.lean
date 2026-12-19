import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef14x340 170 0xd00e00000100000100200000000000000100200000000100200000000100200300400000100000000100200300400000000100200000100200300400000000000100200300000000100200300400500600700800900000000000000100200300400500600700800900000000100000100000100200300400000100200000000100000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 20 "" 16384 6760
#last_grid gridRef14x340 runRef14x340

namespace Ref14x340
def rule := Lift.literal 169 [12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 89, 94, 96, 98, 99, 109, 110, 111, 112, 122, 123, 127, 128, 129, 134, 137, 138, 143, 144, 146, 151, 152, 155, 156, 159, 160, 161, 162, 165, 167]
def split : Second.Split 12 := ⟨7,6,10,2,4,2,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-9,-10),.south⟩
def schedule := 0xd00e00000100000100200000000000000100200000000100200000000100200300400000100000000100200300400000000100200000100200300400000000000100200300000000100200300400500600700800900000000000000100200300400500600700800900000000100000100000100200300400000100200000000100000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 170 schedule :=
  Lift.checked (k:=169) (rs:=[12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 89, 94, 96, 98, 99, 109, 110, 111, 112, 122, 123, 127, 128, 129, 134, 137, 138, 143, 144, 146, 151, 152, 155, 156, 159, 160, 161, 162, 165, 167]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=169) (rs:=[12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 89, 94, 96, 98, 99, 109, 110, 111, 112, 122, 123, 127, 128, 129, 134, 137, 138, 143, 144, 146, 151, 152, 155, 156, 159, 160, 161, 162, 165, 167]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 170 schedule 6760 (start 20) gridRef14x340 := runRef14x340

theorem grid : Lift.gate 170 20 20 frame split 69113
    (Carrier.stop 170 schedule gridRef14x340) = true := by decide +kernel

theorem entered : Lift.Entry rule 69113 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-16,-18,48,42⟩ 169 20 69113
    (Carrier.stop 170 schedule gridRef14x340) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 69113 ≤ 169 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 69113 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 167 [12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 89, 94, 96, 98, 99, 109, 110, 111, 112, 122, 123, 127, 128, 129, 134, 137, 138, 143, 144, 146, 151, 152, 155, 156, 159, 160, 161, 162, 165, 167]

theorem transferred : RawEntry witness split 69113 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 69113 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 69113 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=69113) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (69113+i)) 1052 (-2,-2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=69113) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 169 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 69113 frame ∧
      Highway (fun i => orbit v (69113+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=169) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref14x340
