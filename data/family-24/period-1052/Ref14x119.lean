import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef14x119 214 0xd00e00f01001101201301401500000000000100200000000000000100200000100000000100000000000100000100000100000100200000000100000000100200000000100200300000100000100200000000000000000000100200300000100200300400500600700800000100000000100000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00000000000100000000100200300000100000000000100000100200000100000000000000000000000100200000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 23 "" 16384 18220
#last_grid gridRef14x119 runRef14x119

namespace Ref14x119
def rule := Lift.literal 213 [12, 26, 40, 54, 68, 81, 82, 85, 86, 87, 88, 89, 90, 91, 93, 96, 98, 99, 100, 102, 106, 107, 109, 110, 111, 123, 136, 137, 139, 140, 142, 151, 155, 156, 157, 158, 159, 160, 163, 165, 169, 170, 173, 174, 176, 177, 180, 182, 184, 186, 187, 188, 190, 191, 193, 196, 197, 198, 199, 202, 203, 204]
def split : Second.Split 12 := ⟨9,1,10,0,9,2,rfl,rfl,rfl⟩
def frame : Frame := ⟨(17,-29),.east⟩
def schedule := 0xd00e00f01001101201301401500000000000100200000000000000100200000100000000100000000000100000100000100000100200000000100000000100200000000100200300000100000100200000000000000000000100200300000100200300400500600700800000100000000100000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00000000000100000000100200300000100000000000100000100200000100000000000000000000000100200000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 214 schedule :=
  Lift.checked (k:=213) (rs:=[12, 26, 40, 54, 68, 81, 82, 85, 86, 87, 88, 89, 90, 91, 93, 96, 98, 99, 100, 102, 106, 107, 109, 110, 111, 123, 136, 137, 139, 140, 142, 151, 155, 156, 157, 158, 159, 160, 163, 165, 169, 170, 173, 174, 176, 177, 180, 182, 184, 186, 187, 188, 190, 191, 193, 196, 197, 198, 199, 202, 203, 204]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=213) (rs:=[12, 26, 40, 54, 68, 81, 82, 85, 86, 87, 88, 89, 90, 91, 93, 96, 98, 99, 100, 102, 106, 107, 109, 110, 111, 123, 136, 137, 139, 140, 142, 151, 155, 156, 157, 158, 159, 160, 163, 165, 169, 170, 173, 174, 176, 177, 180, 182, 184, 186, 187, 188, 190, 191, 193, 196, 197, 198, 199, 202, 203, 204]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 214 schedule 18220 (start 23) gridRef14x119 := runRef14x119

theorem grid : Lift.gate 214 15 23 frame split 142062
    (Carrier.stop 214 schedule gridRef14x119) = true := by decide +kernel

theorem entered : Lift.Entry rule 142062 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-19,-32,49,74⟩ 213 23 142062
    (Carrier.stop 214 schedule gridRef14x119) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 142062 ≤ 213 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 142062 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 204 [12, 26, 40, 54, 68, 81, 82, 85, 86, 87, 88, 89, 90, 91, 93, 96, 98, 99, 100, 102, 106, 107, 109, 110, 111, 123, 136, 137, 139, 140, 142, 151, 155, 156, 157, 158, 159, 160, 163, 165, 169, 170, 173, 174, 176, 177, 180, 182, 184, 186, 187, 188, 190, 191, 193, 196, 197, 198, 199, 202, 203, 204]

theorem transferred : RawEntry witness split 142062 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 142062 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 142062 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=142062) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (142062+i)) 1052 (2,-2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=142062) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 213 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 142062 frame ∧
      Highway (fun i => orbit v (142062+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=213) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref14x119
