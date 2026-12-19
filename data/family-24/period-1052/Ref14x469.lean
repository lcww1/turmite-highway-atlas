import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef14x469 170 0xd00e00000100200300400500000000000100200000100200300400500600000000000100200300400500600000100000100000100200000000000000100000100000100200300400000000100000100000000100000000000000000000100000000000100200300400000000100000100000100200300000000000100200000100200000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 20 "" 16384 3891
#last_grid gridRef14x469 runRef14x469

namespace Ref14x469
def rule := Lift.literal 169 [12, 26, 40, 54, 68, 82, 85, 88, 89, 90, 94, 96, 98, 99, 104, 105, 106, 108, 109, 110, 111, 112, 113, 115, 116, 118, 120, 121, 126, 128, 130, 131, 132, 133, 136, 138, 140, 147, 148, 149, 156, 159, 160, 161, 167]
def split : Second.Split 12 := ⟨3,3,1,6,7,11,rfl,rfl,rfl⟩
def frame : Frame := ⟨(14,6),.east⟩
def schedule := 0xd00e00000100200300400500000000000100200000100200300400500600000000000100200300400500600000100000100000100200000000000000100000100000100200300400000000100000100000000100000000000000000000100000000000100200300400000000100000100000100200300000000000100200000100200000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 170 schedule :=
  Lift.checked (k:=169) (rs:=[12, 26, 40, 54, 68, 82, 85, 88, 89, 90, 94, 96, 98, 99, 104, 105, 106, 108, 109, 110, 111, 112, 113, 115, 116, 118, 120, 121, 126, 128, 130, 131, 132, 133, 136, 138, 140, 147, 148, 149, 156, 159, 160, 161, 167]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=169) (rs:=[12, 26, 40, 54, 68, 82, 85, 88, 89, 90, 94, 96, 98, 99, 104, 105, 106, 108, 109, 110, 111, 112, 113, 115, 116, 118, 120, 121, 126, 128, 130, 131, 132, 133, 136, 138, 140, 147, 148, 149, 156, 159, 160, 161, 167]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 170 schedule 3891 (start 20) gridRef14x469 := runRef14x469

theorem grid : Lift.gate 170 30 20 frame split 38208
    (Carrier.stop 170 schedule gridRef14x469) = true := by decide +kernel

theorem entered : Lift.Entry rule 38208 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-16,-12,32,35⟩ 169 20 38208
    (Carrier.stop 170 schedule gridRef14x469) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 38208 ≤ 169 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 38208 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 167 [12, 26, 40, 54, 68, 82, 85, 88, 89, 90, 94, 96, 98, 99, 104, 105, 106, 108, 109, 110, 111, 112, 113, 115, 116, 118, 120, 121, 126, 128, 130, 131, 132, 133, 136, 138, 140, 147, 148, 149, 156, 159, 160, 161, 167]

theorem transferred : RawEntry witness split 38208 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 38208 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 38208 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=38208) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (38208+i)) 1052 (2,-2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=38208) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 169 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 38208 frame ∧
      Highway (fun i => orbit v (38208+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=169) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref14x469
