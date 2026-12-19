import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef14x041 212 0xd00e00000100200300400500600700800900a00b00c00000000000100200000100200000100200300400500000100000100200000000100000000100200000000100200300000100000100200000000000000000000100200300000100200300400500600700800000100000000100000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00000000000100000000100200300000100000000000100000100200000100000000000000000000000100200000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 21 "" 16384 18240
#last_grid gridRef14x041 runRef14x041

namespace Ref14x041
def rule := Lift.literal 211 [12, 26, 40, 54, 68, 81, 82, 85, 86, 87, 88, 89, 90, 91, 93, 96, 98, 99, 100, 102, 106, 107, 109, 110, 111, 123, 136, 137, 139, 140, 142, 151, 155, 156, 157, 158, 159, 160, 163, 165, 169, 170, 173, 174, 176, 177, 180, 182, 188, 191, 194, 195, 196, 209]
def split : Second.Split 12 := ⟨9,7,10,0,3,2,rfl,rfl,rfl⟩
def frame : Frame := ⟨(17,-29),.east⟩
def schedule := 0xd00e00000100200300400500600700800900a00b00c00000000000100200000100200000100200300400500000100000100200000000100000000100200000000100200300000100000100200000000000000000000100200300000100200300400500600700800000100000000100000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00000000000100000000100200300000100000000000100000100200000100000000000000000000000100200000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 212 schedule :=
  Lift.checked (k:=211) (rs:=[12, 26, 40, 54, 68, 81, 82, 85, 86, 87, 88, 89, 90, 91, 93, 96, 98, 99, 100, 102, 106, 107, 109, 110, 111, 123, 136, 137, 139, 140, 142, 151, 155, 156, 157, 158, 159, 160, 163, 165, 169, 170, 173, 174, 176, 177, 180, 182, 188, 191, 194, 195, 196, 209]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=211) (rs:=[12, 26, 40, 54, 68, 81, 82, 85, 86, 87, 88, 89, 90, 91, 93, 96, 98, 99, 100, 102, 106, 107, 109, 110, 111, 123, 136, 137, 139, 140, 142, 151, 155, 156, 157, 158, 159, 160, 163, 165, 169, 170, 173, 174, 176, 177, 180, 182, 188, 191, 194, 195, 196, 209]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 212 schedule 18240 (start 21) gridRef14x041 := runRef14x041

theorem grid : Lift.gate 212 15 21 frame split 134834
    (Carrier.stop 212 schedule gridRef14x041) = true := by decide +kernel

theorem entered : Lift.Entry rule 134834 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-17,-32,47,72⟩ 211 21 134834
    (Carrier.stop 212 schedule gridRef14x041) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 134834 ≤ 211 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 134834 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 196 [12, 26, 40, 54, 68, 81, 82, 85, 86, 87, 88, 89, 90, 91, 93, 96, 98, 99, 100, 102, 106, 107, 109, 110, 111, 123, 136, 137, 139, 140, 142, 151, 155, 156, 157, 158, 159, 160, 163, 165, 169, 170, 173, 174, 176, 177, 180, 182, 188, 191, 194, 195, 196]

theorem transferred : RawEntry witness split 134834 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 134834 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 134834 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=134834) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (134834+i)) 1052 (2,-2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=134834) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 211 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 134834 frame ∧
      Highway (fun i => orbit v (134834+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=211) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref14x041
