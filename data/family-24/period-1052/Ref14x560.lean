import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef14x560 174 0xd00000000100000000000100200300400000100200300400500000000000000000000000000000100200300000100200300000100000100000100200000000000000100000100000100200300400000000100000100000000100000000000000000000100000000000100200300400000000100000100000100200300000000000100200000100200000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 21 "" 16384 6360
#last_grid gridRef14x560 runRef14x560

namespace Ref14x560
def rule := Lift.literal 173 [12, 26, 40, 54, 68, 82, 85, 88, 89, 90, 94, 96, 98, 99, 104, 105, 106, 108, 109, 110, 111, 112, 113, 115, 116, 118, 120, 121, 126, 128, 130, 131, 132, 133, 136, 138, 140, 144, 148, 149, 150, 151, 152, 153, 154, 155, 156, 162, 167, 168, 169, 171, 172]
def split : Second.Split 12 := ⟨6,0,11,3,10,1,rfl,rfl,rfl⟩
def frame : Frame := ⟨(15,5),.east⟩
def schedule := 0xd00000000100000000000100200300400000100200300400500000000000000000000000000000100200300000100200300000100000100000100200000000000000100000100000100200300400000000100000100000000100000000000000000000100000000000100200300400000000100000100000100200300000000000100200000100200000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 174 schedule :=
  Lift.checked (k:=173) (rs:=[12, 26, 40, 54, 68, 82, 85, 88, 89, 90, 94, 96, 98, 99, 104, 105, 106, 108, 109, 110, 111, 112, 113, 115, 116, 118, 120, 121, 126, 128, 130, 131, 132, 133, 136, 138, 140, 144, 148, 149, 150, 151, 152, 153, 154, 155, 156, 162, 167, 168, 169, 171, 172]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=173) (rs:=[12, 26, 40, 54, 68, 82, 85, 88, 89, 90, 94, 96, 98, 99, 104, 105, 106, 108, 109, 110, 111, 112, 113, 115, 116, 118, 120, 121, 126, 128, 130, 131, 132, 133, 136, 138, 140, 144, 148, 149, 150, 151, 152, 153, 154, 155, 156, 162, 167, 168, 169, 171, 172]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 174 schedule 6360 (start 21) gridRef14x560 := runRef14x560

theorem grid : Lift.gate 174 29 21 frame split 53110
    (Carrier.stop 174 schedule gridRef14x560) = true := by decide +kernel

theorem entered : Lift.Entry rule 53110 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-17,-12,35,38⟩ 173 21 53110
    (Carrier.stop 174 schedule gridRef14x560) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 53110 ≤ 173 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 53110 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 172 [12, 26, 40, 54, 68, 82, 85, 88, 89, 90, 94, 96, 98, 99, 104, 105, 106, 108, 109, 110, 111, 112, 113, 115, 116, 118, 120, 121, 126, 128, 130, 131, 132, 133, 136, 138, 140, 144, 148, 149, 150, 151, 152, 153, 154, 155, 156, 162, 167, 168, 169, 171, 172]

theorem transferred : RawEntry witness split 53110 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 53110 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 53110 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=53110) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (53110+i)) 1052 (2,-2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=53110) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 173 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 53110 frame ∧
      Highway (fun i => orbit v (53110+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=173) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref14x560
